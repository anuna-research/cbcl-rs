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
  button.title = 'Copy code';
  button.innerHTML = '<svg width="16" height="16" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" aria-hidden="true"><rect x="8" y="8" width="12" height="13" rx="2"/><path d="M15 8V5a2 2 0 0 0-2-2H5a2 2 0 0 0-2 2v9a2 2 0 0 0 2 2h3"/></svg>';
  button.setAttribute('aria-label', 'Copy code to clipboard');
  const status = document.createElement('span');
  status.setAttribute('role', 'status');

  const frame = document.createElement('div');
  frame.className = 'snippet-frame';
  pre.before(frame);
  frame.append(pre, status, button);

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
