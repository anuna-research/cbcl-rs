const guideToggle = document.getElementById('guide-toggle');
guideToggle.hidden = false;
guideToggle.addEventListener('click', () => {
  const expanded = guideToggle.getAttribute('aria-expanded') === 'true';
  guideToggle.setAttribute('aria-expanded', String(!expanded));
});
