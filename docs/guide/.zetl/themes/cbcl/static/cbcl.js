// Highlight wire messages and dialect definitions using CBCL's atom spellings.
Prism.languages.cbcl = {
  comment: /;[^\r\n]*/,
  string: { pattern: /"(?:\\.|[^"\\])*"/, greedy: true },
  property: /:[^\s();"]+/,
  function: { pattern: /(\(\s*)[^\s():;"]+/, lookbehind: true },
  boolean: /#[tf](?=[\s)]|$)/,
  number: /[+-]?\b\d+(?:\.\d+)?(?:[eE][+-]?\d+)?m?(?=[\s)]|$)/,
  variable: /@[^\s();"]+/,
  punctuation: /[()]/
};
