# Install a dialect in JavaScript

The greeting dialect adds the verb `greet`. This verb expands to the core verb `tell`.

## Install the SDK

Use Node 22.6 or higher. Run this command in your project directory.

```sh
npm install --save-exact @anuna/cbcl@0.3.1
```

## Verify and examine the greeting

Save the example as `greeting.mjs`.

Run `node greeting.mjs`.

```js
import { installDialect, parseDialect } from '@anuna/cbcl';

const source = '(define greeting () @alice (extend greet (who) (tell who "hello")))';
const installed = installDialect(source);
console.log(parseDialect(installed.dialect).name);
```

The program prints `greeting`. The parameter `who` identifies the recipient of the expanded message.

Replace the entire `extend` clause with `(extend tell (who) (ask who "hello"))` and run the program again. The installer reports R3 because the core language already defines `tell`.

## Use the SDK in a browser

Save this page as `index.html` beside `package.json`. The import map resolves the installed package, and `ready()` loads its WebAssembly verifier.

```html
<!doctype html>
<meta charset="utf-8">
<title>CBCL greeting</title>
<output id="result"></output>
<script type="importmap">
  {"imports": {"@anuna/cbcl": "./node_modules/@anuna/cbcl/dist/index.js"}}
</script>
<script type="module">
  import { ready, installDialect, parseDialect } from '@anuna/cbcl';

  await ready();
  const source = '(define greeting () @alice (extend greet (who) (tell who "hello")))';
  const installed = installDialect(source);
  document.querySelector('#result').textContent = parseDialect(installed.dialect).name;
</script>
```

With Python 3 installed, serve the project directory locally.

```sh
python3 -m http.server 8000 --bind 127.0.0.1
```

Open `http://127.0.0.1:8000/`. The page displays `greeting`.

Use the main package to parse and install dialects. Use `@anuna/cbcl/object` for contracts and thread state. Use `@anuna/cbcl/view` for presentations.

Continue to [[poll|Count a vote]] to use a stateful dialect.
