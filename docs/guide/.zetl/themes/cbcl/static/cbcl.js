// Import maps contain JSON even though their enclosing element is a script.
Prism.languages.insertBefore('markup', 'script', {
  'import-map': {
    pattern: /(<script\s+type=["']importmap["']\s*>)[\s\S]+?(?=<\/script>)/i,
    lookbehind: true,
    greedy: true,
    inside: Prism.languages.json
  }
});

// Atom boundaries follow the CBCL reader. In particular, +1.0 and -.5 are symbols.
const cbclSymbol = /(?:[A-Za-z_./!?+*<>=@][A-Za-z0-9_./!?+*<>=@-]*|-(?:[A-Za-z_./!?+*<>=@-][A-Za-z0-9_./!?+*<>=@-]*)?)/;
Prism.languages.cbcl = {
  comment: /;[^\r\n]*/,
  string: { pattern: /"(?:\\.|[^"\\])*"/, greedy: true },
  boolean: /#[tf]/,
  property: /:[A-Za-z0-9_./!?+*<>=@-]+/,
  variable: /@[A-Za-z0-9_./!?+*<>=@-]*/,
  number: {
    pattern: /(^|[\s(])(-?\d+(?:\.\d+)?m|-?\d+(?:\.\d*)?(?:[eE][+-]?\d+)?)(?=$|[\s();"])/,
    lookbehind: true
  },
  function: { pattern: new RegExp('(\\(\\s*)' + cbclSymbol.source), lookbehind: true },
  symbol: cbclSymbol,
  punctuation: /[()]/
};

// Markdown uses unlabelled code spans for individual language forms.
// Treat ambiguous bare names as CBCL only when they belong to the guide's vocabulary.
const cbclNames = new Set((
  'define shape verb role value with-roles extend tell choice Sushi max-list begin tick number progress check drop open ' +
  'lww-map integer vote lang propose lunch-vote meta ask reply ok error hello bye cancel envelope signed with-limits ' +
  'initial exists count set-union lww-per-signer histogram greet who approvals enough reviewers sealed-approvals close ' +
  'name source target float decimal nonnegative multi-value-register multi-value-map last latest-per-signer latest-per-key ' +
  'register-per-key events lift stable scalar fault read and supersede approve dialect address body-address author roles bounds ' +
  'thread id root initiator opener observation accepted-count frontier mark elements bottom top join contribute project ' +
  'bounded-counter delivery parcel literal cond agent string symbol keyword bool list hlc then any all chair greeting'
).split(' '));
for (const code of document.querySelectorAll('article :not(pre) > code:not([class])')) {
  const text = code.textContent;
  if (text.startsWith('(') || /^[:#"<>+=\\]/.test(text) || /^@(?!anuna\/)/.test(text) ||
      /^-?\.?\d/.test(text) || cbclNames.has(text) || /^(?:bounds|roles) /.test(text)) {
    code.classList.add('language-cbcl', 'inline-cbcl');
  }
}

// Preserve host-language quotes and delimiters when a string contains a CBCL frame.
Prism.hooks.add('after-highlight', ({ element, language }) => {
  if (!['js', 'javascript', 'rust', 'bash', 'sh', 'html', 'markup'].includes(language)) return;
  for (const token of element.querySelectorAll('.token.string, .token.raw-string')) {
    const text = token.textContent;
    const start = text.indexOf('(');
    const end = text.lastIndexOf(')');
    if (start < 0 || end <= start) continue;
    if (!/^(?:r#*)?["'`]?$/.test(text.slice(0, start))) continue;
    if (!/^\((?:define|lang|tell|intend|admit|fold|acts|@\w+)\b/.test(text.slice(start))) continue;
    const inner = document.createElement('span');
    inner.className = 'embedded-cbcl';
    // A Rust format field still belongs to Rust inside the frame.
    const grammar = language === 'rust'
      ? { interpolation: /\{[A-Za-z_]\w*\}/, ...Prism.languages.cbcl }
      : Prism.languages.cbcl;
    inner.innerHTML = Prism.highlight(text.slice(start, end + 1), grammar, 'cbcl');
    token.replaceChildren(text.slice(0, start), inner, text.slice(end + 1));
  }
});
