// Prism's Bash grammar recognises standard utilities. Include the tools used in this guide.
Prism.languages.insertBefore('bash', 'function', {
  'guide-command': { pattern: /^(?:cargo|npm|node|cbcl-cli)(?=\s|$)/m, alias: 'function' }
});
