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

The report names the dialect, counts its performatives and shows resource bounds. A failed check exits with a nonzero status, so you can use the command in a build script. Use the host’s registry installation path when loading a dialect into an application.
