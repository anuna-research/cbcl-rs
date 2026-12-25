# Examine CBCL at the terminal

Install the command-line toolkit with Cargo:

```sh
cargo install cbcl-cli --version 0.3.1 --locked
```

## Read a message

```sh
cbcl-cli parse '(tell @bob "hello")'
```

The command prints the parsed message as JSON. Examine the recipient and the body in the output.

## Check a dialect file

Save the greeting definition from [[rust|the Rust quickstart]] or [[javascript|the JavaScript quickstart]] as plain CBCL in `greeting.cbcl`. Read it on standard input:

```sh
cbcl-cli verify < greeting.cbcl
```

The report gives the dialect name, the number of verbs, and the resource limits. If a check fails, the command returns a nonzero exit status. A build script can use this status to stop the build. Use the registry to install a dialect in an application.

## Analyse coordination before opening a thread

If your installed CLI lacks `analyse`, use the source build. Run this command from the repository root.

```sh
cargo run --locked -q -p cbcl-cli -- analyse coordination < dialects/example-collective-tickets.cbcl
```

The report describes the evidence each step can require. It does not run a verifier or contact participants. See [[witnesses|Witnesses]] for how to read the minima and the limits of the analysis.
