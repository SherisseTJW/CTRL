To compile and run:
```
dune exec compiler test.c --profile release
as -g result.asm -o result.o
ld -o result result.o
./result
```

Using `gdb`: `gdb -tui ./result`
- Note that in order to get symbols and debug in `gdb`, we need the `-g` flag in the `as` command, and cannot have the `-s` flag in the `ld` command
