type 'a node = { elt : 'a; loc : Range.t }

(** val no_loc : 'a1 -> 'a1 node **)

let no_loc x =
  { elt = x; loc = Range.norange }

type id = string

type ty =
| TFloat
| TInt
| TBool
and ret_ty =
| RetVoid
| RetVal of ty

type unop =
| Neg
| Lognot

type puop = 
| DASHDASH
| PLUSPLUS

type binop =
| Add
| Sub
| Mul
| Eq
| Neq
| Lt
| Lte
| Gt
| Gte
| Logand
| Logor
| Logxor
| Lshift
| Rshift

type exp =
| CNull of ret_ty
| CFloat of float
| CInt of int64
| CBool of bool
| Var of ty * id
| Id of id
| Bop of binop * exp node * exp node
| Uop of unop * exp node
| Idx of id * int64

type cfield = id * exp node

type vdecl = id * exp node

type stmt =
| Assn of exp node * exp node
| Decl of vdecl
| Ret of exp node option
| Puop of puop * exp node
| For of vdecl * exp node * stmt node * stmt node list
| While of exp node * stmt node list
| If of exp node * stmt node list
| Struct of exp node * exp node list
| Array of exp node * exp node
| Break

type block = stmt node list

type fdecl = { frtyp : ret_ty; fname : id; args : (ty * id) list; body : block }

type field = { fieldName : id; ftyp : ty }

type decl =
| Gfdecl of fdecl node

type prog = decl list
