# cbcl-cli

Use the Common Business Communication Language (CBCL) command-line toolkit
to inspect a message or verify a dialect definition. Cargo installs the
executable as `cbcl-cli`.

```sh
cargo install cbcl-cli --locked
cbcl-cli parse '(tell @bob "hello")'
cbcl-cli verify '(define greeting () @alice (extend greet (who) (tell who "hello")))'
cbcl-cli analyse coordination '(define greeting () @alice (extend greet (who) (tell who "hello")))'
cbcl-cli --help
```

## Static coordination

`cbcl-cli analyse coordination` reads a definition or an ordered `(dialects …)`
bundle from its argument or stdin. Use `--json` for the structural evidence
plans and `--validators @a,@b,@c,@d` for an instance-supplied quorum roster.
An unresolved requirement is reported as unknown. Parse, installation and
roster errors exit with a failure status.

[CBCL project and tutorials](https://github.com/anuna-research/cbcl-rs)
