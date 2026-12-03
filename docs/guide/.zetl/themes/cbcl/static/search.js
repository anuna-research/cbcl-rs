const guideDialog = document.getElementById('search-dialog');
const queryInput = document.getElementById('search-query');
const resultsList = document.getElementById('search-results');
const searchStatus = document.getElementById('search-status');
const index = window.cbclGuideIndex;

function searchGuide() {
  const terms = queryInput.value.trim().toLowerCase().split(/\s+/).filter(Boolean);
  resultsList.replaceChildren();
  if (!terms.length) {
    searchStatus.textContent = 'Search by page title, section, or keyword.';
    return;
  }

  const matches = [];
  for (const doc of index.docs) {
    const title = doc.secs[0]?.h || doc.n;
    for (const section of doc.secs) {
      const fields = [title, section.h, section.t].map(value => (value || '').toLowerCase());
      if (!terms.every(term => fields.some(field => field.includes(term)))) continue;
      const score = terms.reduce((sum, term) =>
        sum + Number(fields[0].includes(term)) * 2 + Number(fields[1].includes(term)) * 4, 0);
      matches.push({ doc, title, section, score });
    }
  }

  matches.sort((a, b) => b.score - a.score);
  searchStatus.textContent = matches.length === 1 ? '1 matching section' : matches.length + ' matching sections';
  for (const { doc, title, section } of matches) {
    const anchor = document.createElement('a');
    anchor.href = guideDialog.dataset.root + doc.s + '/' + guideDialog.dataset.indexFile + '#line-' + section.l;
    anchor.textContent = title === section.h ? title : title + ' · ' + section.h;
    const item = document.createElement('li');
    item.append(anchor);
    resultsList.append(item);
  }
}

function openGuideSearch() {
  guideDialog.showModal();
  queryInput.focus();
  queryInput.select();
  searchGuide();
}

const searchButton = document.getElementById('open-search');
const appleKeyboard = /Mac|iPhone|iPad|iPod/.test(navigator.platform);
document.getElementById('search-shortcut').textContent = appleKeyboard ? '⌘ K' : 'Ctrl K';
searchButton.setAttribute('aria-keyshortcuts', appleKeyboard ? 'Meta+K' : 'Control+K');
searchButton.addEventListener('click', openGuideSearch);
queryInput.addEventListener('input', searchGuide);
queryInput.addEventListener('keydown', event => {
  if (event.key === 'Enter') resultsList.querySelector('a')?.click();
});
guideDialog.addEventListener('keydown', event => {
  if (event.isComposing || event.altKey || event.ctrlKey || event.metaKey || event.shiftKey) return;
  if (event.key !== 'ArrowDown' && event.key !== 'ArrowUp') return;
  const down = event.key === 'ArrowDown';
  let next;
  if (event.target === queryInput) {
    if (!down) return;
    next = resultsList.querySelector('a');
  } else if (resultsList.contains(event.target)) {
    const item = event.target.closest('li');
    const sibling = down ? item.nextElementSibling : item.previousElementSibling;
    next = sibling?.querySelector('a') || (down ? event.target : queryInput);
  }
  if (next) {
    event.preventDefault();
    next.focus();
  }
});
document.addEventListener('keydown', event => {
  if (guideDialog.open && event.key === 'Escape') {
    event.preventDefault();
    guideDialog.close();
    return;
  }
  if (event.key.toLowerCase() === 'k' && (event.metaKey || event.ctrlKey) && !event.altKey && !event.shiftKey) {
    event.preventDefault();
    if (!guideDialog.open) openGuideSearch();
    else queryInput.focus();
    return;
  }
  if (guideDialog.open || event.ctrlKey || event.metaKey || event.altKey) return;
  if (event.key === '/' && !event.target.closest('input, textarea, [contenteditable]')) {
    event.preventDefault();
    openGuideSearch();
  }
});
