async function copySnippet(text) {
  try {
    await navigator.clipboard.writeText(text);
    return true;
  } catch {
    // Some browsers restrict clipboard access for local files.
    const input = document.createElement('textarea');
    input.className = 'clipboard-source';
    input.value = text;
    document.body.append(input);
    try {
      input.select();
      return document.execCommand('copy');
    } finally {
      input.remove();
    }
  }
}

for (const code of document.querySelectorAll('main pre > code')) {
  const pre = code.parentElement;
  const button = document.createElement('button');
  button.type = 'button';
  button.className = 'copy-snippet';
  button.textContent = 'Copy';
  button.setAttribute('aria-label', 'Copy code to clipboard');
  const status = document.createElement('span');
  status.setAttribute('role', 'status');

  const bar = document.createElement('div');
  bar.className = 'snippet-actions';
  bar.append(status, button);
  pre.before(bar);

  let timer;
  button.addEventListener('click', async () => {
    clearTimeout(timer);
    try {
      status.textContent = await copySnippet(code.textContent) ? 'Copied' : 'Copy failed';
    } catch {
      status.textContent = 'Copy failed';
    }
    button.focus({ preventScroll: true });
    timer = setTimeout(() => { status.textContent = ''; }, 2500);
  });
}
