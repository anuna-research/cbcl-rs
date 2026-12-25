# cbcl-cli

Use the Common Business Communication Language (CBCL) command-line toolkit
to inspect a message or verify a dialect definition. Cargo installs the
executable as `cbcl-cli`.

```sh
cargo install cbcl-cli --locked
cbcl-cli parse '(tell @bob "hello")'
cbcl-cli verify '(define greeting () @alice (extend greet (who) (tell who "hello")))'
cbcl-cli --help
```

[CBCL project and tutorials](https://github.com/anuna-research/cbcl-rs)
