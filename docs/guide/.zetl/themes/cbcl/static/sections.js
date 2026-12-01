const article = document.querySelector('main article');
const headings = Array.from(article.querySelectorAll('h2[id], h3[id]'));
if (headings.length > 1) {
  const contents = document.createElement('details');
  contents.className = 'contents';
  const summary = document.createElement('summary');
  summary.textContent = 'On this page';
  contents.append(summary);
  const list = document.createElement('ul');
  for (const heading of headings) {
    const anchor = document.createElement('a');
    anchor.href = '#' + heading.id;
    anchor.textContent = heading.textContent;
    const item = document.createElement('li');
    item.append(anchor);
    list.append(item);
  }
  contents.append(list);
  headings[0].before(contents);
}
