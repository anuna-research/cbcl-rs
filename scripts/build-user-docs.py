"""Build one release of the guide and refresh the static release catalog."""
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

with tempfile.TemporaryDirectory(dir=site) as tmp:
    build = Path(tmp) / tag
    env = os.environ.copy()
    if env.get("NO_COLOR") == "1":
        env["NO_COLOR"] = "true"
    subprocess.run(["zetl", "-d", "docs/guide", "build", "--theme", "cbcl",
                    "-o", str(build)], check=True, env=env)
    shutil.copyfile("docs/cbcl-grammar.abnf", build / "cbcl-grammar.abnf")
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
<title>CBCL documentation</title><script>
const url = new URL({json.dumps(target)}, location.href);
url.search = location.search;
url.hash = location.hash;
location.replace(url.href);
</script><meta http-equiv="refresh" content="0;url={link}">
<a href="{link}">Open the latest CBCL guide</a></html>
""")
    page.with_suffix(".html.br").unlink(missing_ok=True)


redirect(site / "index.html", f"{latest}/index.html")
for page in (site / latest).rglob("index.html"):
    relative = page.relative_to(site / latest)
    target = "../" * len(relative.parts) + latest + "/" + relative.as_posix()
    redirect(site / "latest" / relative, target)
    if len(relative.parts) > 1:
        redirect(site / relative, target[3:])

catalog = site / "versions"
catalog.mkdir(exist_ok=True)
links = "".join(f'<li><a href="../{v}/index.html">{v}</a>'
                f'{" (latest)" if v == latest else ""}</li>' for v in versions)
(catalog / "index.html").write_text(
    '<!doctype html><html lang="en"><meta charset="utf-8"><title>CBCL versions</title>'
    f'<h1>CBCL documentation versions</h1><ul>{links}</ul></html>\n')
