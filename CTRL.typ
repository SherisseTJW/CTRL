#import "preamble.typ": *

#let title = "Compiler to Reversible Language (CTRL)"
#let abstract = []

#show: note_page.with(title, abstract)

= Introduction

The main code file in terms of actually defining the reversible code generated is `codegen.ml`. 

In general, the function names should be self-explanatory. 
I.e., `cmp_binop` contains the code related to compiling Binary Operations.

When it comes to understanding what is considered 'legal' in our compiler, refer to `parser.mly` for the rules, as well as `lexer.mll` for the tokens. Additionally, refer to `ast.ml` for the building of the AST when parsing the source program file.

`x86.ml` handles the definition of various `x86` operands, registers and printing, both for usage in terms of debugging as well as enabling the generation of the reversible code.

Finally, `driver.ml` handles the flow of the program in terms of processing the source program file, and the output to the target file. 

You can explore the other files as well, however, the above are the main ones. 

= Compilation

== Data Movement Instructions

You will find that `movq` or `leaq` are used on their own only for Assignment Operations. However, they are frequently used in relation to other Operations, such as Binary Operations. 

For example, if you have an `x = 1 + 2` statement in your source program, a possible assembly code that it compiles to is:

```
movq $2, %r10
addq $1, %r10
movq %r10, %r11
```

Of course, note that there are many different ways that the same statement can be compiled. I.e., you could move $2$ to `%r11` directly then proceed to do an Add operation. Regardless, the idea is the same here: That `movq` and `leaq` operations can often be seen as a result of performing some other operation besides assignment ones.  

In order to ensure reversibility, for all of these data movement instructions, you will have to add preceding code to store the old values. 

== Conditional Statements

Conditional Statements (along with Loops) are the major source of headaches in this project. 

Note that for the generated assembly code to be logically reversible, branches have to be taken into account in terms of ensuring that we do not execute the wrong code when reversing the program.

== Loops

`for` Loops by themselves are not difficult as they have clear endpoints which we can easily simulate. 

Loops become more complicated when you consider `break` statements, as well as possibly infinite `while` loops. 

= Conclusion

== Future Steps

1. Creating the Program Inverter to actually reverse the program
2. Extending the compiler to the full _x86_ ISA
