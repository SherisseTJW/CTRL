# Compiler to Reversible Language (CTRL)

This project was started as part of my Undergraduate Final Year Project (FYP) at the National University of Singapore (NUS).

If you have access to DSpace (If you are a NUS Staff/Student), the full FYP Report for this project is uploaded [here](https://dl.comp.nus.edu.sg/items/b28d1a88-3e68-4ad5-bece-2c0eac3aa34c).

## Instructions

To compile and run:
```
dune exec compiler test.c --profile release
as -g result.asm -o result.o
ld -o result result.o
./result
```

Using `gdb`: `gdb -tui ./result`
- Note that in order to get symbols and debug in `gdb`, we need the `-g` flag in the `as` command, and cannot have the `-s` flag in the `ld` command
