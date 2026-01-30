open X86

type uid = string
type tid = string

type bop = 
| Add 
| Sub 
| Mul
| Eq
| Neq

type op =
| Null
| Id of uid
| Const of int64

type ty = 
| Void
| I64
| Namedt of tid

type insn = 
| Binop of bop * ty * op * op
| Load of ty * op
| Store of ty * op * op

type term =
| Ret of (ty * operand) option

type block = { insns : (uid * insn) list; term : (uid * term) }
type cfg = block * (lbl * block) list

type layout = (uid * X86.operand) list
