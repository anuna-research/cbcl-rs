# Install a dialect in JavaScript

A dialect gives a name to a set of allowed messages. Here you’ll install a greeting dialect whose `greet` verb expands to a core `tell` message.

## Install the SDK

In a Node project using Node 22.6 or later, run:

```sh
npm install @anuna/cbcl
```

## Verify and inspect the greeting

Save this as `greeting.mjs` and run `node greeting.mjs`.

```js
import { installDialect, parseDialect } from '@anuna/cbcl';

const source = '(define greeting () @alice (extend greet (who) (tell who "hello")))';
const installed = installDialect(source);
console.log(parseDialect(installed.dialect).name);
```

You should see `greeting`. The parameter `who` becomes the recipient of the expanded message. Installation throws on an invalid definition. For example, change the new verb’s name from `greet` to `tell` and run again to see the core-verb preservation check.

## Use the SDK in a browser

Import `ready` from the same package and call `await ready()` before the first synchronous verifier call. The package includes the WebAssembly verifier. Use the main entry point for parsing and installation, `@anuna/cbcl/object` for contracts and thread state, and `@anuna/cbcl/view` for dialect-bound presentations.

Continue to [[poll|Count a vote]] to use a stateful dialect.
