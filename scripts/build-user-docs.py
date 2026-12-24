"""Build one release of the guide and refresh the static release catalog."""
import hashlib
import html
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

site = Path(sys.argv[1]).resolve()
site.mkdir(parents=True, exist_ok=True)
version = json.loads(Path("js/package.json").read_text())["version"]
tag = "v" + version
pattern = r"v(\d+)\.(\d+)\.(\d+)"
if not re.fullmatch(pattern, tag):
    sys.exit("Expected a stable CBCL release number")
if f'[workspace.package]\nversion = "{version}"' not in Path("Cargo.toml").read_text():
    sys.exit("The Rust and JavaScript release numbers differ")

def version_highlighting_assets(build):
    assets = ("guide.css", "vendor/prism.js", "cbcl.js")
    revisions = {}
    for name in assets:
        asset = build / "_static" / name
        digest = hashlib.sha256(asset.read_bytes()).hexdigest()[:16]
        revisions[f'_static/{name}"'] = f'_static/{name}?v={digest}"'

    for page in build.rglob("*.html"):
        source = page.read_text()
        updated = source
        for original, versioned in revisions.items():
            updated = updated.replace(original, versioned)
        if updated != source:
            page.write_text(updated)
            page.with_suffix(".html.br").unlink(missing_ok=True)


def link_witness_reference(build):
    # The guide reuses the repository reference pages. Link between their
    # generated routes and keep examples and proofs at the same revision.
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    repo = f"https://git.anuna.io/anuna-research/cbcl-rs/src/commit/{revision}/"
    for slug, other in (("witnesses", "canonical-encoding"), ("canonical-encoding", "witnesses")):
        for extension, start in (("html", 'href="'), ("md", "](")):
            page = build / slug / f"index.{extension}"
            source = page.read_text()
            source = source.replace(start + other + ".md", start + f"../{other}/index.{extension}")
            source = source.replace(start + "quorum-runtime.md", start + repo + "docs/reference/quorum-runtime.md")
            source = source.replace(start + "../../", start + repo)
            page.write_text(source)
            page.with_suffix(page.suffix + ".br").unlink(missing_ok=True)


def add_section_links(page):
    # Use zetl's rendered heading IDs, including its handling of duplicate titles.
    source = page.read_text()
    start = source.find("<article>")
    if start == -1:
        return
    end = source.index("</article>", start)
    headings = list(re.finditer(r'<h([23]) id="([^"]+)">(.*?)</h\1>',
                                source[start:end], re.DOTALL))
    if len(headings) < 2:
        return
    links = []
    for heading in headings:
        title = re.sub(r"<[^>]+>", "", heading[3])
        links.append(f'<li><a href="#{heading[2]}">{title}</a></li>')
    contents = ('<details class="contents"><summary>On this page</summary><ul>'
                + "".join(links) + "</ul></details>")
    offset = start + headings[0].start()
    page.write_text(source[:offset] + contents + source[offset:])
    page.with_suffix(".html.br").unlink(missing_ok=True)


def write_llms_index(build):
    pages = {p.parent.name: p for p in sorted(build.glob("*/index.md"))}
    first = ("quick-start", "concepts", "javascript", "rust", "language", "examples")
    lines = [f"# CBCL documentation {tag}", "",
             "> CBCL lets participants define a conversation protocol, check messages, "
             "and calculate state from accepted acts."]
    base = f"https://cbcl-docs.anuna.io/{tag}"
    route = [
        ("dialects", "Write the dialect", "Save a complete definition."),
        ("cli", "Verify the definition", "Check the verifier report and exit status."),
        ("javascript", "Install in JavaScript", "Check the installed dialect name."),
        ("rust", "Install in Rust", "Install the dialect in the registry."),
        ("protocols", "Replay the shipment trace", "Check pending, accepted, and rejected releases."),
        ("js-host", "Read the poll state", "Check the verdicts and the final tally."),
    ]
    lines.extend(["", "## Author and test a protocol", ""])
    for slug, label, result in route:
        lines.append(f"- [{label}]({base}/{slug}/index.md) — {result}")

    def markdown_link(match):
        slug, label = match.groups()
        if slug not in pages:
            raise ValueError(f"Unknown guide page in wikilink: {slug}")
        return f"[{label or slug}]({base}/{slug}/index.md)"

    for page in pages.values():
        # Keep literal wikilinks in fenced examples and inline code.
        parts = re.split(r"(^```[^\n]*\n.*?^```[^\n]*$|`[^`\n]+`)", page.read_text(),
                         flags=re.MULTILINE | re.DOTALL)
        for i in range(0, len(parts), 2):
            parts[i] = re.sub(r"\[\[([^|\]]+)(?:\|([^\]]+))?\]\]", markdown_link, parts[i])
        page.write_text("".join(parts))
        page.with_suffix(".md.br").unlink(missing_ok=True)

    for section, slugs in [("Start here", first),
                           ("Guide and reference", [slug for slug in pages if slug not in first])]:
        lines.extend(["", f"## {section}", ""])
        for slug in slugs:
            page = pages[slug]
            title = next(line[2:].strip() for line in page.read_text().splitlines()
                         if line.startswith("# "))
            lines.append(f"- [{title}]({base}/{slug}/index.md)")
    (build / "llms.txt").write_text("\n".join(lines) + "\n")
    (build / "llms.txt.br").unlink(missing_ok=True)


with tempfile.TemporaryDirectory(dir=site) as tmp:
    build = Path(tmp) / tag
    env = os.environ.copy()
    if env.get("NO_COLOR") == "1":
        env["NO_COLOR"] = "true"
    subprocess.run(["zetl", "-d", "docs/guide", "build", "--theme", "cbcl",
                    "-o", str(build)], check=True, env=env)
    version_highlighting_assets(build)
    write_llms_index(build)
    link_witness_reference(build)
    for page in build.glob("*/index.html"):
        add_section_links(page)
    shutil.copyfile("docs/cbcl-grammar.abnf", build / "cbcl-grammar.abnf")
    shutil.copyfile("LICENSE", build / "LICENSE.txt")
    for asset in ("dialects/count-to-one-hundred.cbcl", "dialects/checklist.cbcl",
                  "dialects/example-coin.cbcl", "test-vectors/contracts/signing-v8.json",
                  "test-vectors/state-role-root-migration.json", "test-vectors/state-pre-lvar-bytes.json"):
        shutil.copy(asset, build)
    index = (build / "search-index.json").read_text()
    json.loads(index)
    (build / "_static/search-index.js").write_text("window.cbclGuideIndex = " + index)
    previous = Path(tmp) / "previous"
    if (site / tag).exists():
        (site / tag).rename(previous)
    try:
        build.rename(site / tag)
    except OSError:
        if previous.exists():
            previous.rename(site / tag)
        raise

versions = sorted((p.name for p in site.iterdir() if re.fullmatch(pattern, p.name)
                   and (p / "index.html").is_file()),
                  key=lambda name: tuple(map(int, name[1:].split("."))), reverse=True)
latest = versions[0]


def redirect(page, target):
    page.parent.mkdir(parents=True, exist_ok=True)
    link = html.escape(target, quote=True)
    page.write_text(f"""<!doctype html><html lang="en"><meta charset="utf-8">
<meta name="description" content="Open the latest stable CBCL user guide.">
<title>CBCL documentation</title><script>
const url = new URL({json.dumps(target)}, location.href);
url.search = location.search;
url.hash = location.hash;
location.replace(url.href);
</script><meta http-equiv="refresh" content="0;url={link}">
<a href="{link}">Open the latest CBCL guide</a></html>
""")
    page.with_suffix(".html.br").unlink(missing_ok=True)


shutil.copyfile(site / latest / "llms.txt", site / "llms.txt")
(site / "llms.txt.br").unlink(missing_ok=True)
(site / "robots.txt").write_text("User-agent: *\nAllow: /\n")
redirect(site / "index.html", f"{latest}/index.html")
for page in (site / latest).rglob("index.html"):
    relative = page.relative_to(site / latest)
    target = "../" * len(relative.parts) + latest + "/" + relative.as_posix()
    redirect(site / "latest" / relative, target)
    if len(relative.parts) > 1:
        redirect(site / relative, target[3:])

catalog = site / "versions"
catalog.mkdir(exist_ok=True)
def version_picker(prefix, current=None):
    items = []
    for release in versions:
        active = ' aria-current="page"' if release == current else ''
        items.append(f'<li><a href="{prefix}{release}/index.html"{active}>{release}</a></li>')
    return ('<details class="release-menu"><summary aria-label="Documentation version: '
            + (current or "choose a release") + '">' + (current or "Choose a version")
            + '</summary><ul>' + "".join(items) + '</ul></details>')


for release in versions:
    for page in (site / release).rglob("*.html"):
        prefix = "../" * len(page.relative_to(site).parts[:-1])
        source = page.read_text()
        updated = re.sub(r'<select class="release-picker".*?</select>|<details class="release-menu">.*?</details>', version_picker(prefix, release),
                         source, flags=re.DOTALL)
        if updated != source:
            page.write_text(updated)
            page.with_suffix(".html.br").unlink(missing_ok=True)

(catalog / "index.html").write_text(
    '<!doctype html><html lang="en"><meta charset="utf-8"><title>CBCL versions</title>'
    '<meta name="description" content="Browse CBCL documentation by release.">'
    '<meta name="viewport" content="width=device-width, initial-scale=1">'
    f'<link rel="stylesheet" href="../{latest}/_static/guide.css">'
    f'<header><a href="../{latest}/index.html"><strong>CBCL</strong> / Documentation</a></header>'
    f'<main class="release-catalog"><h1>Documentation versions</h1>{version_picker("../")}</main></html>\n')
