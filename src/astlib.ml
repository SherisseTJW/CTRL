(* astlib.ml *)

(* Helper functions of abstract syntax of trees. *)
(******************************************************************************)

open Format
open Ast
(* open Range *)

(* Precedence for expressions and operators *)
(* Higher precedences bind more tightly     *)

let prec_of_binop = function
| Mul | Add | Sub | Logand | Logxor | Logor -> 100
| Lshift | Rshift -> 90
(* | Add | Sub -> 100 *)
(* | Logand | Logxor | Logor -> 100 *)
| Lt  | Lte | Gt | Gte -> 70
| Eq  | Neq -> 60

let prec_of_unop = function _ -> 110

let prec_of_exp = function
| Bop (o,_,_) -> prec_of_binop o
| Uop (o,_) -> prec_of_unop o
| _ -> 130


(* Pretty Printer for AST *)
let string_of_unop = function
| Neg -> "-"
| Lognot -> "~"

let string_of_puop = function
| DASHDASH -> "--"
| PLUSPLUS -> "++"

let string_of_binop = function
| Mul     -> "*"
| Add     -> "+"
| Sub     -> "-"
| Eq      -> "=="
| Neq     -> "!=" 
| Lt      -> "<"
| Lte     -> "<="
| Gt      -> ">"
| Gte     -> ">="
| Logand  -> "&&"
| Logor   -> "||"
| Logxor  -> "^"
| Lshift  -> "<<"
| Rshift  -> ">>"

let print_id_aux fmt (x:id) = pp_print_string fmt x

let rec print_list_aux fmt sep pp l =
  begin match l with
    | []    -> ()
    | [h]   -> pp fmt h
    | h::tl -> pp fmt h; sep ();
	           print_list_aux fmt sep pp tl
  end

let rec print_ty_aux fmt t =
  let pps = pp_print_string fmt in
  match t with
  | TInt          -> pps "int"
  | TFloat        -> pps "float"
  | TBool         -> pps "bool"

and print_ret_ty_aux fmt t =
  let pps = pp_print_string fmt in
  begin match t with
    | RetVoid       -> pps "void"
    | RetVal t      -> print_ty_aux fmt t
  end

and print_exp_aux level fmt e =
  let pps = pp_print_string fmt in
  let ppsp = pp_print_space fmt in
  let this_level = prec_of_exp e.elt in

  if this_level < level then pps "(";
  begin match e.elt with
    | CNull r -> print_ret_ty_aux fmt r; pps "null"
    | CInt  v -> pps (Int64.to_string v)
    | CFloat v -> pps (Float.to_string v)
    | CBool b -> pps (if b then "true" else "false")
    | Var (t, id) -> 
        print_ty_aux fmt t; 
        print_id_aux fmt id
    | Id id -> print_id_aux fmt id
    | Bop (o,l,r) ->
        pp_open_box fmt 0;
        print_exp_aux this_level fmt l;
        ppsp (); pps (string_of_binop o); ppsp ();
        print_exp_aux this_level fmt r;
        pp_close_box fmt ()
    | Uop (o,v) ->
        pp_open_box fmt 0;
        pps (string_of_unop o);
        print_exp_aux this_level fmt v;
        pp_close_box fmt ()
    | Idx (id, i) -> 
        print_id_aux fmt id;
        pps (Int64.to_string i)
  end; if this_level < level then pps ")"

and print_cfield_aux l fmt (name, exp) =
  pp_open_box fmt 0; 
  pp_print_string fmt name; 
  pp_print_string fmt "="; print_exp_aux l fmt exp;
  pp_close_box fmt ();

and print_exps_aux l r fmt es =
  let pps = pp_print_string fmt in
  pps l;
  pp_open_hvbox fmt 0;
  print_list_aux fmt
    (fun () -> pps ","; pp_print_space fmt())
    (fun fmt -> fun e -> print_exp_aux 0 fmt e) es;
  pp_close_box fmt ();
  pps r

let print_vdecl_aux semi fmt (id, init) =
  let pps = pp_print_string fmt in
  let ppsp = pp_print_space fmt in
  pp_open_hbox fmt ();
  pps "var "; print_id_aux fmt id;
  ppsp (); pps " ="; ppsp ();
  print_exp_aux 0 fmt init; pps semi;
  pp_close_box fmt ()

let rec print_block_aux fmt stmts =
  let pps = pp_print_string fmt in
  let ppsp = pp_print_space fmt in
  let ppnl = pp_force_newline fmt in

  if (List.length stmts) > 0 then
    begin pps "{"; ppnl (); pps "  ";
          pp_open_vbox fmt 0;
          print_list_aux fmt (fun () -> ppsp ()) print_stmt_aux stmts;
          pp_close_box fmt ();
          ppnl (); pps "}"
    end
  else pps "{ }"

and print_cond_aux fmt b_then opt_b_else =
  let pps = pp_print_string fmt in
  print_block_aux fmt b_then;
  begin match opt_b_else with
    | [] -> ()
    | b_else -> pps " else "; print_block_aux fmt b_else
  end

and print_stmt_aux fmt s =
  let pps = pp_print_string fmt in
  let ppsp = pp_print_space fmt in

  begin match s.elt with
    | Puop (o, v) ->
        pp_open_box fmt 0;
        pps (string_of_puop o);
        print_exp_aux 0 fmt v;
        pp_close_box fmt ()

    | Decl d -> print_vdecl_aux ";" fmt d

    | Assn (p,e) ->
        pp_open_box fmt 0;
	    print_exp_aux 0 fmt p;
	    pps " ="; ppsp ();
	    print_exp_aux 0 fmt e;
	    pps ";"; pp_close_box fmt ()

    | Ret (eo) ->
        pps "return";
        begin match eo with
          | None -> ()
          | Some e -> pps " "; print_exp_aux 0 fmt e
        end; pps ";"

    | For(decl, e, s, body) ->
	    pps "for ("; pp_open_hvbox fmt 0;
        print_list_aux fmt (fun () -> pps ","; ppsp ()) (print_vdecl_aux "") [decl];
        pps ";"; ppsp ();
	      print_exp_aux 0 fmt e;
	    pps ";"; ppsp ();
      print_stmt_aux fmt s;
	    pp_close_box fmt ();
	    pps ") "; print_block_aux fmt body

    | While(e, body) -> 
      pps "while ("; 
        print_exp_aux 0 fmt e;
      pps ") ";
      print_block_aux fmt body

    | If(e, body) -> 
      pps "if ("; 
        print_exp_aux 0 fmt e;
      pps ") ";
      print_block_aux fmt body
    
    | Struct (p, elems) -> 
        pps "Struct (";
        pps ")";

    | Array (p, elems) -> 
        pps "Array (";
        pps ")";

    | Break -> pps "break";
  end

let print_fdecl_aux fmt {elt={frtyp; fname; args; body}; _} =
  let pps = pp_print_string fmt in
  let ppsp = pp_print_space fmt in
  let ppnl = pp_force_newline fmt in

  print_ret_ty_aux fmt frtyp;
  pps @@ Printf.sprintf " %s(" fname;
  pp_open_hbox fmt ();
  print_list_aux fmt (fun () -> pps ","; ppsp ())
    (fun fmt -> fun (t, id) ->
      print_ty_aux fmt t;
      pps " ";
      print_id_aux fmt id;
    ) args;
  pp_close_box fmt ();
  pps ") "; print_block_aux fmt body; ppnl ()

let print_field fmt f =
  let pps = pp_print_string fmt in
  pp_open_hbox fmt ();
  print_ty_aux fmt f.ftyp; pps " "; pps f.fieldName;
  pp_close_box fmt ()

let print_decl_aux fmt g =
  begin match g with
    | Gfdecl f -> print_fdecl_aux fmt f
  end

let print_prog_aux fmt p =
  let ppnl = pp_force_newline fmt in
  pp_open_vbox fmt 0;
  List.iter (fun g -> print_decl_aux fmt g; ppnl (); ppnl ()) p;
  pp_close_box fmt ()

let print ppx x : unit =
  pp_open_hvbox std_formatter 0;
  ppx std_formatter x;
  pp_close_box std_formatter ();
  pp_print_newline std_formatter ()

let string_of ppx x : string =
  pp_open_hvbox str_formatter 0;
  ppx str_formatter x;
  pp_close_box str_formatter ();
  flush_str_formatter ()

let print_prog (p:prog) : unit = print print_prog_aux p
let string_of_prog (p:prog) : string = string_of print_prog_aux p

let print_stmt (s:stmt node) : unit = print print_stmt_aux s
let string_of_stmt (s:stmt node) : string = string_of print_stmt_aux s

let print_block (b:block) : unit = print print_block_aux b
let string_of_block (b:block) : string = string_of print_block_aux b

let print_exp (e:exp node) : unit = print (print_exp_aux 0) e
let string_of_exp (e:exp node) : string = string_of (print_exp_aux 0) e

let print_ty (t:ty) : unit = print print_ty_aux t
let string_of_ty (t:ty) : string = string_of print_ty_aux t

(* AST to ML *)

let sp = Printf.sprintf

let ml_string_of_list (f: 'a -> string) (l: 'a list) : string =
  sp "[ %s ]" (String.concat " ; " (List.map f l))

let ml_string_of_option (f: 'a -> string) (o: 'a option) : string =
  begin match o with
  | None -> sp "None"
  | Some x -> sp "Some (%s)" (f x)
  end

let ml_string_of_node (f: 'a -> string) ({elt;loc}: 'a node) =
  sp "{ elt = %s; loc = %s }" (f elt) (Range.ml_string_of_range loc)

let rec ml_string_of_ty (t:ty) : string =
  match t with
  | TInt -> "TInt"
  | TFloat -> "TFloat"
  | TBool -> "TBool"

and ml_string_of_ret_ty r =
  match r with
  | RetVoid -> "TVoid"
  | RetVal t -> ml_string_of_ty t

let ml_string_of_id : id -> string = (sp "\"%s\"")

let ml_string_of_binop : binop -> string = function
  | Add     -> "Add"
  | Sub     -> "Sub" 
  | Mul     -> "Mul" 
  | Eq      -> "Eq" 
  | Neq     -> "Neq" 
  | Lt      -> "Lt" 
  | Lte     -> "Lte" 
  | Gt      -> "Gt" 
  | Gte     -> "Gte" 
  | Logand  -> "Logand"
  | Logor   -> "Logor"
  | Logxor  -> "Logxor"
  | Lshift  -> "Lshift"
  | Rshift  -> "Rshift"

let ml_string_of_unop : unop -> string = function
  | Neg    -> "Neg"
  | Lognot -> "Lognot"

let ml_string_of_puop : puop -> string = function
  | DASHDASH    -> "DASHDASH"
  | PLUSPLUS -> "PLUSPLUS"

let rec ml_string_of_exp_aux (e: exp) : string =
  begin match e with 
    | CNull r -> sp "CNull %s" (ml_string_of_ret_ty r)
    | CInt i -> sp "CInt %LiL" i
    | CFloat f -> sp "CFloat %f" f
    | CBool b -> sp "CBool %b" b 
    | Var (ty, id) -> sp "Var (%s, %s)" (ml_string_of_ty ty) (ml_string_of_id id)
    | Id id -> sp "Id %s" (ml_string_of_id id)
    | Bop (b, e1, e2) -> sp "Bop (%s,%s,%s)"
        (ml_string_of_binop b) (ml_string_of_exp e1) (ml_string_of_exp e2)
    | Uop (u, e) -> sp "Uop (%s, %s)"
        (ml_string_of_unop u) (ml_string_of_exp e)
    | Idx (id, i) -> sp "Idx (%s, %LiL)"
        (ml_string_of_id id) i
  end

and ml_string_of_exp (e:exp node) : string = 
  ml_string_of_node ml_string_of_exp_aux e

and ml_string_of_elem_list (el: exp node list) : string = 
  let rec ml_string_of_elem_list_aux (el: exp node list) (acc: string) : string = 
    match el with
    | [] -> acc
    | cur :: rest -> begin
        let acc = acc ^ (ml_string_of_exp cur) in
        ml_string_of_elem_list_aux rest acc;
      end
    in 
    ml_string_of_elem_list_aux el ""

and ml_string_of_field ((id, exp) : cfield) : string =
  sp "%s = %s;" (ml_string_of_id id) (ml_string_of_exp exp)

let ml_string_of_vdecl_aux (id,init:vdecl) : string =
  sp "(%s, %s)"
  (ml_string_of_id id) (ml_string_of_exp init)

let ml_string_of_vdecl (d:vdecl node) : string =
  ml_string_of_node ml_string_of_vdecl_aux d

let rec ml_string_of_stmt_aux (s:stmt) : string =
  match s with
  | Assn (p, e) -> sp "Assn (%s,%s)" (ml_string_of_exp p) (ml_string_of_exp e)
  | Decl d -> sp "Decl (%s)" (ml_string_of_vdecl_aux d)
  | Ret e -> sp "Ret (%s)" (ml_string_of_option ml_string_of_exp e)
  | Puop (u, e) -> sp "Puop (%s, %s)"
        (ml_string_of_puop u) (ml_string_of_exp e)
  | For (d,e,s,b) -> sp "For (%s,%s,%s,%s)"
                        (ml_string_of_vdecl_aux d) 
                        (ml_string_of_exp e)
                        (ml_string_of_stmt s) (ml_string_of_block b)
  | While (e, b) -> sp "While (%s, %s)"
                      (ml_string_of_exp e)
                      (ml_string_of_block b)
  | If (e, b) -> sp "If (%s, %s)"
                      (ml_string_of_exp e)
                      (ml_string_of_block b)
  | Struct (p, elems) -> sp "Struct (%s, %s)"
                                  (ml_string_of_exp p)
                                  (ml_string_of_elem_list elems)
  | Array (p, e) -> sp "Array (%s, %s)"
                                  (ml_string_of_exp p)
                                  (ml_string_of_exp e)
  | Break -> sp "Break"

and ml_string_of_stmt (s:stmt node) : string =
  ml_string_of_node ml_string_of_stmt_aux s

and ml_string_of_block (b:block) : string =
  ml_string_of_list ml_string_of_stmt b

let ml_string_of_args : (ty * id) list -> string =
  ml_string_of_list (fun (t,i) ->
    sp "(%s,%s)" (ml_string_of_ty t) (ml_string_of_id i))

let rec ml_string_of_fdecl_aux (f:fdecl) : string =
  sp "{ rtyp = %s; name = %s; args = %s; body = %s }"
  (ml_string_of_ret_ty f.frtyp) (ml_string_of_id f.fname)
  (ml_string_of_args f.args) (ml_string_of_block f.body)

and ml_string_of_fdecl (f:fdecl node) : string =
  ml_string_of_node ml_string_of_fdecl_aux f

let ml_string_of_decl : decl -> string = function
  | Gfdecl f -> sp "Gfdecl (%s)" (ml_string_of_fdecl f)

let ml_string_of_prog : prog -> string =
  ml_string_of_list ml_string_of_decl
