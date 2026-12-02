const guideToggle = document.getElementById('guide-toggle');
guideToggle.addEventListener('click', () => {
  const expanded = guideToggle.getAttribute('aria-expanded') === 'true';
  guideToggle.setAttribute('aria-expanded', String(!expanded));
});

const releaseLink = document.querySelector('.release-link');
const releases = window.cbclGuideReleases;
if (releases?.length) {
  const picker = document.createElement('select');
  picker.className = 'release-picker';
  picker.setAttribute('aria-label', 'Documentation version');
  const root = document.getElementById('search-dialog').dataset.root;
  const current = new URL(root, location.href).pathname.split('/').filter(Boolean).pop();
  for (const version of releases) {
    picker.add(new Option(version, version, false, version === current));
  }
  picker.addEventListener('change', () => {
    location.assign(new URL('../' + picker.value + '/index.html', releaseLink.href));
  });
  releaseLink.replaceWith(picker);
}
