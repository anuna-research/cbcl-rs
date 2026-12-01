# Inspect CBCL at the terminal

Install the command-line toolkit with Cargo:

```sh
cargo install cbcl-cli --locked
```

## Read a message

```sh
cbcl-cli parse '(tell @bob "hello")'
```

The command prints the parsed message as JSON. Use this to inspect the recipient and body before passing text to your application.

## Check a dialect file

Save the greeting definition from [[rust|the Rust quickstart]] or [[javascript|the JavaScript quickstart]] as plain CBCL in `greeting.cbcl`. Read it on standard input:

```sh
cbcl-cli verify < greeting.cbcl
```

The report gives the dialect name, the number of verbs, and the resource limits. If a check fails, the command returns a nonzero exit status. A build script can use this status to stop the build. Use the registry to install a dialect in an application.
