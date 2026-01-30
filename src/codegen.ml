open X86
open Ast
open Context

type cmp_result = X86.ins list * X86.operand
type lbl_blk = string * X86.ins list

let lookup m x = List.assoc x m
let build_idx_uid id i = id ^ "_" ^ (string_of_int i)

let lbl_c = ref 0
let blks = ref []

let heap_name = "heap"
let start_blk_lbl = "_start"
let cur_main_blk_lbl = ref "_start" 

let exit_loop_lbl = ref ""

let op1 = Reg R08
let op2 = Reg R09

(* NOTE: When moving the original value, just take current dataMovementInsnCount * dataSize B *)
let dataMovementInsnCount = ref 0
let dataSize = 8

let get_heap_addr (curInsnCount: int) : operand = 
  let insn = Ind3 (Lit(Int64.of_int (dataSize * curInsnCount)), Rbx) in
  dataMovementInsnCount := curInsnCount + 1;
  insn

let gen_lbl (id: string) : string =
  lbl_c := !lbl_c + 1;
  (* Will return the formatted string without printing onto stdout / anywhere else *)
  Printf.sprintf "_%s%d" id (!lbl_c)

let append_to_blk_if_exists (lbl: string) insns : bool =
  let found = ref false in
  blks := List.map (fun (l, blk) ->
    if l = lbl then (
      found := true;
      (l, blk @ insns)
    ) else
      (l, blk)
  ) !blks;
  !found

let offset = ref 0

(* let arg_loc (n : int) : operand = *)
(*   match n with  *)
(*   | 0 -> X86.Reg Rdi *)
(*   | 1 -> X86.Reg Rsi *)
(*   | 2 -> X86.Reg Rdx *)
(*   | 3 -> X86.Reg Rcx *)
(*   | 4 -> X86.Reg R08 *)
(*   | 5 -> X86.Reg R09 *)
(*   | _ -> begin *)
(*     let offset = (n - 4) * 8 in *)
(*     X86.Ind3(Lit (Int64.of_int offset), Rbp) *)
(*   end *)

let add_uid_to_layout acc (uid_to_add: uid) : layout = 
    let cur_op = Ind3(Lit (Int64.of_int (!offset)), R11) in
    let cur = (uid_to_add, cur_op) in
    offset := !offset + 8;
    cur :: acc

let stack_layout (args: (Ast.ty * tid) list) (body: Ast.stmt Ast.node list) : layout = 
  let cur_layout = List.fold_left (fun acc (_, tid) -> 
    add_uid_to_layout acc tid
  ) [] args
  in

  List.fold_left (fun acc stmt -> 
    match stmt.elt with
    | Ast.Assn (e1, e2) -> begin
      let id = match e1.elt with
        | Id x -> x
        | Var (_, id) -> id
        | _ -> "Not a valid lhs assn"
      in

      add_uid_to_layout acc id
    end
    | Ast.Decl d | Ast.For (d, _, _, _) -> begin
      let (id, _) = d in
      add_uid_to_layout acc id
    end
    | Ast.Struct (p, elems) -> begin
      let id = match p.elt with
      | Var (_, id) -> id
      | _ -> "Not a valid lhs assn for Struct"
      in

      let rec add_elem_to_layout acc (elems: exp node list) (num: int) : layout = match elems with
        | [] -> acc
        | cur :: rest -> begin
            let idx_uid = build_idx_uid id num in
            let nxt = add_uid_to_layout acc idx_uid in
            add_elem_to_layout nxt rest (num + 1)
        end
      in

      add_elem_to_layout acc elems 0
    end
    | Ast.Array (p, e) -> begin
      let id = match p.elt with
      | Var (_, id) -> id
      | _ -> failwith "Not a valid lhs assn for Struct"
      in

      let count = match e.elt with
      | CInt i -> i
      | _ -> failwith "Not a valid size for array"
      in

      let rec add_default_to_layout acc (count: int) : layout = 
        if count <= 0 then acc
        else begin
          let idx_uid = build_idx_uid id (count - 1) in
          let nxt = add_uid_to_layout acc idx_uid in
          add_default_to_layout nxt (count - 1)
        end
      in

      add_default_to_layout acc (Int64.to_int count)
    end
    | _ -> acc
  ) cur_layout body

(* ----------------------------------------------------------------  *)

let compile_fdecl (fdecl: Ast.fdecl) (f_layout: layout) = 
  let rec cmp_mul (mult: int64) (base: int64) (acc: X86.ins list) : X86.ins list =
    if mult > Int64.one then begin
      let tmp = acc @ [
        (Addq, [Imm (Lit base); Reg R08]);
      ] in
      cmp_mul (Int64.pred mult) base tmp
    end
    else acc
  in

  let cmp_rhs (elt: Ast.exp) (e_count: int) : cmp_result = 
    match elt with
    | CFloat f -> begin
      failwith "cmp_rhs: Cfloat"
    end
    | CInt x -> begin
      let dest = 
        if e_count = 1 then Reg R08 
        else Reg R09 
      in

      let heap_addr = get_heap_addr !dataMovementInsnCount in
      let insns = [
        (Movq, [dest; heap_addr]);
        (Movq, [Imm (Lit x); dest]);
      ] in

      (insns, dest);
      end
    | CBool b -> begin
        let dest = 
          if e_count = 1 then Reg R08 
          else Reg R09 
        in

        let bool_val = if b then 1L else 0L in

        let heap_addr = get_heap_addr !dataMovementInsnCount in
        let insns = [
          (Movq, [dest; heap_addr]);
          (Movq, [Imm (Lit bool_val); dest])
        ] in

        (insns, dest);
      end
    | Id id -> begin
      let src = lookup f_layout id in
      ([], src)
    end
    | _ -> 
    failwith "TODO"
  in

  let cmp_constant (elt: Ast.exp) : int64 = 
    match elt with 
    | CInt x -> x
    | CFloat f -> failwith "cmp_constant: CFloat"
    | CBool b -> if b then 1L else 0L
    | _ -> failwith "Not an integer or boolean constant value"
  in

  let cmp_uop (elt: Ast.unop) (e: Ast.exp) : cmp_result =
    match elt with 
    | Neg -> begin
      match e with
      | CFloat f -> begin
        failwith "cmp_uop: CFloat"
      end
      | CInt x -> begin
        let dest_reg = Reg R15 in
        let reg_heap_addr = get_heap_addr !dataMovementInsnCount in
        let flag_heap_addr = get_heap_addr !dataMovementInsnCount in

        let flag_insns = [ 
          (Pushfq, []);
          (Movq, [dest_reg; reg_heap_addr]);
          (Popq, [dest_reg]);
          (Movq, [dest_reg; flag_heap_addr]);
        ] in

        let heap_addr = get_heap_addr !dataMovementInsnCount in
        let insns = [
          (Movq, [Reg R08; heap_addr]);
          (Movq, [Imm (Lit x); Reg R08]);
          (Negq, [Reg R08])
        ] in

        (flag_insns @ insns, Reg R08);
        end
      | Id id -> begin
        let dest = lookup f_layout id in

        let dest_reg = Reg R15 in
        let reg_heap_addr = get_heap_addr !dataMovementInsnCount in
        let flag_heap_addr = get_heap_addr !dataMovementInsnCount in

        let flag_insns = [ 
          (Pushfq, []);
          (Movq, [dest_reg; reg_heap_addr]);
          (Popq, [dest_reg]);
          (Movq, [dest_reg; flag_heap_addr]);
        ] in

        let insns = [
          (Negq, [dest]);
        ] in

        (flag_insns @ insns, dest);
      end
      | _ -> failwith "Invalid exp for Negation"
    end
    | Lognot -> begin
      match e with 
      | CBool b -> begin
        let negated_b_val = if b then 0L else 1L in
        let heap_addr = get_heap_addr !dataMovementInsnCount in
        let insns = [
          (Movq, [Reg R08; heap_addr]);
          (Movq, [Imm (Lit negated_b_val); Reg R08]);
          (Negq, [Reg R08])
        ] in

        (insns, Reg R08);
      end
        | CInt x -> begin
          let heap_addr = get_heap_addr !dataMovementInsnCount in
          let insns = [
            (Movq, [Reg R08; heap_addr]);
            (Movq, [Imm (Lit x); Reg R08]);
            (Notq, [Reg R08])
          ] in

          (insns, Reg R08);
          end
      | Id id -> begin
        let dest = lookup f_layout id in

        let insns = [
          (Notq, [dest]);
        ] in

        (insns, dest);
        end
      | CFloat f -> begin
        failwith "Lognot CFloat"
      end
      | _ -> failwith "Invalid exp for Logical Negation"
      end
  in

  let cmp_puop (elt: Ast.puop) (e: Ast.exp) =
    match elt with
    | DASHDASH -> begin
      match e with 
      | CFloat f -> begin
        failwith "TODO: cmp_puop - CFloat"
      end
      | CInt x -> begin
        let val1 = cmp_constant e in

        let dest_reg = Reg R15 in
        let reg_heap_addr = get_heap_addr !dataMovementInsnCount in
        let flag_heap_addr = get_heap_addr !dataMovementInsnCount in

        let heap_addr = get_heap_addr !dataMovementInsnCount in
        [
          (Pushfq, []);
          (Movq, [dest_reg; reg_heap_addr]);
          (Popq, [dest_reg]);
          (Movq, [dest_reg; flag_heap_addr]);

          (Movq, [Reg R08; heap_addr]);
          (Movq, [Imm (Lit val1); Reg R08]);
          (Decq, [Reg R08])
        ]
      end
      | Id id -> begin
        let src = lookup f_layout id in

        let dest_reg = Reg R15 in
        let reg_heap_addr = get_heap_addr !dataMovementInsnCount in
        let flag_heap_addr = get_heap_addr !dataMovementInsnCount in

        [
          (Pushfq, []);
          (Movq, [dest_reg; reg_heap_addr]);
          (Popq, [dest_reg]);
          (Movq, [dest_reg; flag_heap_addr]);

          (Decq, [src]);
        ]
      end
      | _ -> failwith "Invalid exp for Puop DASHDASH"
    end

    | PLUSPLUS -> begin
      match e with 
      | CFloat f -> begin
        failwith "TODO: cmp_puop - CFloat"
      end
      | CInt x -> begin
        let val1 = cmp_constant e in

        let dest_reg = Reg R15 in
        let reg_heap_addr = get_heap_addr !dataMovementInsnCount in
        let flag_heap_addr = get_heap_addr !dataMovementInsnCount in


        let heap_addr = get_heap_addr !dataMovementInsnCount in
        [
          (Pushfq, []);
          (Movq, [dest_reg; reg_heap_addr]);
          (Popq, [dest_reg]);
          (Movq, [dest_reg; flag_heap_addr]);

          (Movq, [Reg R08; heap_addr]);
          (Movq, [Imm (Lit val1); Reg R08]);
          (Incq, [Reg R08])
        ]
      end
      | Id id -> begin
        let dest = lookup f_layout id in

        let dest_reg = Reg R15 in
        let reg_heap_addr = get_heap_addr !dataMovementInsnCount in
        let flag_heap_addr = get_heap_addr !dataMovementInsnCount in

        [
          (Pushfq, []);
          (Movq, [dest_reg; reg_heap_addr]);
          (Popq, [dest_reg]);
          (Movq, [dest_reg; flag_heap_addr]);

          (Incq, [dest])
        ]
      end
      | _ -> failwith "Invalid exp for Puop PLUSPLUS"
    end
  in

  let cmp_binop (elt: Ast.binop) (e1: Ast.exp) (e2: Ast.exp) : cmp_result = 
    match elt with
    | Add -> begin
      let (src_insns, src) = cmp_rhs e1 1 in
      let (dest_insns, dest) = cmp_rhs e2 2 in

      let dest_reg = Reg R15 in
      let reg_heap_addr = get_heap_addr !dataMovementInsnCount in
      let flag_heap_addr = get_heap_addr !dataMovementInsnCount in

      let flag_insns = [ 
        (Pushfq, []);
        (Movq, [dest_reg; reg_heap_addr]);
        (Popq, [dest_reg]);
        (Movq, [dest_reg; flag_heap_addr]);
      ] in

      let heap_addr = get_heap_addr !dataMovementInsnCount in
      let insns = [
        (Movq, [Reg R08; heap_addr]);
        (Movq, [src; Reg R08]);
        (Addq, [Reg R08; dest]);
      ] in

      (src_insns @ dest_insns @ flag_insns @ insns, dest);
    end
    | Sub -> begin
      let (src_insns, src) = cmp_rhs e1 1 in
      let (dest_insns, dest) = cmp_rhs e2 2 in

      let dest_reg = Reg R15 in
      let reg_heap_addr = get_heap_addr !dataMovementInsnCount in
      let flag_heap_addr = get_heap_addr !dataMovementInsnCount in

      let flag_insns = [ 
        (Pushfq, []);
        (Movq, [dest_reg; reg_heap_addr]);
        (Popq, [dest_reg]);
        (Movq, [dest_reg; flag_heap_addr]);
      ] in


      let insns = [
        (Subq, [src; dest]);
      ] in

      (src_insns @ dest_insns @ flag_insns @ insns, dest);
    end
    | Mul -> begin
      (* For now, restrict mul to be int * int, no variables allowed *)
      let base = cmp_constant e1 in
      let mult = cmp_constant e2 in

      let heap_addr = get_heap_addr !dataMovementInsnCount in
      let tmp = [
        (Movq, [Reg R08; heap_addr]);
        (Movq, [Imm (Lit base); Reg R08]);
      ] in

      let insns = tmp @ cmp_mul mult base [] in
      (insns, Reg R08);
    end 
    | Logor -> begin
        let (src_insns, src) = cmp_rhs e1 1 in
        let (dest_insns, dest) = cmp_rhs e2 2 in

        let dest_reg = Reg R15 in
        let reg_heap_addr = get_heap_addr !dataMovementInsnCount in
        let flag_heap_addr = get_heap_addr !dataMovementInsnCount in

        let flag_insns = [ 
          (Pushfq, []);
          (Movq, [dest_reg; reg_heap_addr]);
          (Popq, [dest_reg]);
          (Movq, [dest_reg; flag_heap_addr]);
        ] in

        let heap_addr = get_heap_addr !dataMovementInsnCount in
        let insns = [
          (Movq, [Reg R08; heap_addr]);
          (Movq, [dest; Reg R08]);
          (Orq, [src; dest])
        ] in

        (src_insns @ dest_insns @ flag_insns @ insns, dest);
      end
    | Logand -> begin
        let (src_insns, src) = cmp_rhs e1 1 in
        let (dest_insns, dest) = cmp_rhs e2 2 in

        let dest_reg = Reg R15 in
        let reg_heap_addr = get_heap_addr !dataMovementInsnCount in
        let flag_heap_addr = get_heap_addr !dataMovementInsnCount in

        let flag_insns = [ 
          (Pushfq, []);
          (Movq, [dest_reg; reg_heap_addr]);
          (Popq, [dest_reg]);
          (Movq, [dest_reg; flag_heap_addr]);
        ] in


        let heap_addr = get_heap_addr !dataMovementInsnCount in
        let insns = [
          (Movq, [Reg R08; heap_addr]);
          (Movq, [dest; Reg R08]);
          (Andq, [src; dest])
        ] in

        (src_insns @ dest_insns @ flag_insns @ insns, dest);
      end
    | Logxor -> begin
        let (src_insns, src) = cmp_rhs e1 1 in
        let (dest_insns, dest) = cmp_rhs e2 2 in

        let dest_reg = Reg R15 in
        let reg_heap_addr = get_heap_addr !dataMovementInsnCount in
        let flag_heap_addr = get_heap_addr !dataMovementInsnCount in

        let flag_insns = [ 
          (Pushfq, []);
          (Movq, [dest_reg; reg_heap_addr]);
          (Popq, [dest_reg]);
          (Movq, [dest_reg; flag_heap_addr]);
        ] in

        let insns = [
          (Xorq, [src; dest])
        ] in

        (src_insns @ dest_insns @ flag_insns @ insns, dest);
      end
    | Lshift -> begin
        let (dest_insns, dest) = cmp_rhs e1 1 in
        let amt = cmp_constant e2 in

        let dest_reg = Reg R15 in

        let reg_heap_addr = get_heap_addr !dataMovementInsnCount in
        let flag_heap_addr = get_heap_addr !dataMovementInsnCount in
        let flag_insns = [ 
          (Pushfq, []);
          (Movq, [dest_reg; reg_heap_addr]);
          (Popq, [dest_reg]);
          (Movq, [dest_reg; flag_heap_addr]);
        ] in
        
        let heap_addr = get_heap_addr !dataMovementInsnCount in
        let insns = [
          (Movq, [Reg R08; heap_addr]);
          (Movq, [dest; Reg R08]);
          (Shlq, [Imm (Lit amt); dest])
        ] in

        (dest_insns @ flag_insns @ insns, dest);
      end
    | Rshift -> begin
        let (dest_insns, dest) = cmp_rhs e1 1 in
        let amt = cmp_constant e2 in

        let dest_reg = Reg R15 in
        let reg_heap_addr = get_heap_addr !dataMovementInsnCount in
        let flag_heap_addr = get_heap_addr !dataMovementInsnCount in
        let flag_insns = [ 
          (Pushfq, []);
          (Movq, [dest_reg; reg_heap_addr]);
          (Popq, [dest_reg]);
          (Movq, [dest_reg; flag_heap_addr]);
        ] in
        
        let heap_addr = get_heap_addr !dataMovementInsnCount in
        let insns = [
          (Movq, [Reg R08; heap_addr]);
          (Movq, [dest; Reg R08]);
          (Shrq, [Imm (Lit amt); dest])
        ] in

        (dest_insns @ flag_insns @ insns, dest);
      end
    | _ -> failwith "Not a Binop / Unimplemented Binop"
  in

  let cmp_exp (elt: Ast.exp) : cmp_result =
    match elt with
    | CNull ty -> failwith "Cannot compile Null constant in exp"
    | Var (ty, id) -> failwith "Cannot compile Var constant in exp"

    | Id id -> begin
      let target = lookup f_layout id in
      ([], target)
    end

    | CBool b -> begin
        let heap_addr = get_heap_addr !dataMovementInsnCount in
        let b_val = if b then 1L else 0L in
        let insns = [
          (Movq, [Reg R08; heap_addr]);
          (Movq, [Imm (Lit b_val); Reg R08]);
        ]
        in
        (insns, Reg R08);
      end
    | CFloat f -> begin
      failwith "TODO: cmp_exp - CFloat"
    end

    | CInt x -> begin
        let heap_addr = get_heap_addr !dataMovementInsnCount in
        let insns = [
          (Movq, [Reg R08; heap_addr]);
          (Movq, [Imm (Lit x); Reg R08]);
        ] in
        (insns, Reg R08);
      end

    | Bop (op, e1, e2) -> cmp_binop op e1.elt e2.elt
    | Uop (op, e) -> cmp_uop op e.elt

    | Idx (id, i) -> begin
        let idx_uid = build_idx_uid id (Int64.to_int i) in
        let loc = lookup f_layout idx_uid in

        let heap_addr = get_heap_addr !dataMovementInsnCount in
        let insns = [
          (Movq, [Reg R08; heap_addr]);
          (Movq, [loc; Reg R08]);
        ] in
        (insns, Reg R08)
    end
  in

  let cmp_lhs (elt: Ast.exp) : operand =
    match elt with
    | Var (_, id) | Id id -> lookup f_layout id
    | Idx (id, i) -> 
        let idx_uid = build_idx_uid id (Int64.to_int i) in
        lookup f_layout idx_uid
    | _ -> failwith "Invalid lhs exp"
  in

  let rec cmp_stmt (elt: Ast.stmt) (exit_lbl: string option) : X86.ins list =
    match elt with
    | Puop (op, e) -> cmp_puop op e.elt
    | Assn (e1, e2) -> begin
        let dest = cmp_lhs e1.elt in
        let (exp_insn, src) = cmp_exp e2.elt in

        let heap_addr_r15 = get_heap_addr !dataMovementInsnCount in
        let insns = exp_insn @ [
          (Movq, [Reg R15; heap_addr_r15]);
          (Movq, [src; Reg R15]);
          (Movq, [Reg R15; dest])
        ] in

        insns
      end
    | Ret (Some ret) ->
      let insns = match ret.elt with
      | CBool b -> begin
          let heap_addr = get_heap_addr !dataMovementInsnCount in
          let b_val = if b then 1L else 0L in
          let insns = [
            (Movq, [Reg Rdi; heap_addr]);
            (Movq, [Imm (Lit b_val); Reg Rdi]);
          ] in

          insns
        end
      | Id x -> begin
        let loc = lookup f_layout x in

        let heap_addr = get_heap_addr !dataMovementInsnCount in
        let insns = [
          (Movq, [Reg Rdi; heap_addr]);
          (Movq, [loc; Reg Rdi]);
        ] in

        insns
      end
      | CFloat f -> begin
        failwith "return exp: CFloat"
      end
      | CInt x -> begin
        let heap_addr = get_heap_addr !dataMovementInsnCount in
        let insns = [ 
          (Movq, [Reg Rdi; heap_addr]);
          (Movq, [Imm (Lit x); Reg Rdi]); 
        ] in

        insns
      end
      | Uop (op, e) -> begin
        failwith "Uop return not implemented"
      end
      | Bop (op, e1, e2) -> begin
        failwith "Bop return not implemented"
      end
      | _ -> failwith "Not a valid return exp"
      in insns
    | Ret None -> []
    | Decl d -> begin
        failwith "TODO: VDecl stmt"
      end
    | For (d, e, s, b) -> begin 
        let id, init_exp = d in

        let init_val = match init_exp.elt with
        | CInt x -> x
        | _ -> failwith "Invalid init value for For Loop"
        in 

        let stmt_e = match s.elt with 
          | Assn (_, e) -> e 
          | _ -> failwith "Invalid statement for For Loop" 
        in 

        let incre_val = match stmt_e.elt with 
        | Bop (op, e1, e2) -> cmp_constant e2.elt
        | _ -> failwith "Invalid increment value for For Loop"
        in

        let (op, e1, e2) = begin match e.elt with
          | Bop (op, e1, e2) -> (op, e1.elt, e2.elt)
          | _ -> failwith "Not a valid condition exp"
        end in
        let bound = cmp_constant e2 in

        (* Find id, initialize with init_val and update *)
        let id_loc = lookup f_layout id in
        let init_insns = [
          (Movq, [Imm (Lit init_val); id_loc])
        ] in

        let update_insn = [
          (Addq, [Imm (Lit incre_val); id_loc])
        ] in

        let rec cmp_condition (i: int64) (step: int64) (bound: int64) (bop: binop) (block: stmt node list) (update_insn: X86.ins list) = 
          match bop with
          | Lt -> begin
              if i >= bound then begin
                let aftLoop_lbl = gen_lbl "aftLoop" in
                cmp_block [] !cur_main_blk_lbl (Some aftLoop_lbl);
                cur_main_blk_lbl := aftLoop_lbl;
              end
              else begin
                let nxt = Int64.add i step in
                cmp_block block !cur_main_blk_lbl None;
                cmp_insn_block update_insn !cur_main_blk_lbl None;
                cmp_condition nxt step bound bop block update_insn
              end
            end
          | Lte -> begin
              if i > bound then begin
                let aftLoop_lbl = gen_lbl "aftLoop" in
                cmp_block [] !cur_main_blk_lbl (Some aftLoop_lbl);
                cur_main_blk_lbl := aftLoop_lbl;
              end
              else begin
                let nxt = Int64.add i step in
                cmp_block block !cur_main_blk_lbl None;
                cmp_insn_block update_insn !cur_main_blk_lbl None;
                cmp_condition nxt step bound bop block update_insn
              end
            end
          | Gt -> begin
              if i <= bound then begin
                let aftLoop_lbl = gen_lbl "aftLoop" in
                cmp_block [] !cur_main_blk_lbl (Some aftLoop_lbl);
                cur_main_blk_lbl := aftLoop_lbl;
              end
              else begin
                let nxt = Int64.add i step in
                cmp_block block !cur_main_blk_lbl None;
                cmp_insn_block update_insn !cur_main_blk_lbl None;
                cmp_condition nxt step bound bop block update_insn
              end
            end
          | Gte -> begin
              if i <= bound then begin
                let aftLoop_lbl = gen_lbl "aftLoop" in
                cmp_block [] !cur_main_blk_lbl (Some aftLoop_lbl);
                cur_main_blk_lbl := aftLoop_lbl;
              end
              else begin
                let nxt = Int64.add i step in
                cmp_block block !cur_main_blk_lbl None;
                cmp_insn_block update_insn !cur_main_blk_lbl None;
                cmp_condition nxt step bound bop block update_insn
              end
            end
          | _ -> failwith "Unsupported conditional"
        in

        cmp_insn_block init_insns !cur_main_blk_lbl None;
        cmp_condition init_val incre_val bound op b update_insn;
        []
      end

    | Break -> begin
      match exit_lbl with
      | Some(lbl) -> begin
        (* FIX: Reversibility... *)
        failwith "TODO: Cmp break"
        (* [ *)
        (*     (Movq, [Reg Rsi; false_rax_heap_addr]); *)
        (*     (Leaq, [Ind3 (Lit (8L), Rip); Reg Rsi]); *)
        (*     (Movq, [Reg Rsi; false_heap_addr]); *)
        (*     (Jmp, [Imm (Lbl aftCnd_lbl)]); *)
        (* ] *)
      end
      | _ -> failwith "Break insn found with no exit label. Is this without a for loop?"
    end

    | While (e, b) -> begin
      failwith "TODO: cmp_stmt while"
    end

    | If (e, b) -> begin
        let cnd_lbl = gen_lbl "cnd" in
        let aftCnd_lbl = gen_lbl "aftCnd" in

        let cnd_insns = begin match e.elt with
        | Bop (bop, e1, e2) -> begin
            let (e1_insns, e1_op) = match e1.elt with
              | CInt x -> begin
                  let heap_addr = get_heap_addr !dataMovementInsnCount in
                  let insns = [
                    (Movq, [Reg R08; heap_addr]);
                    (Movq, [Imm (Lit x); Reg R08]);
                  ] in
                  (insns, Reg R08);
                end
              | Id x -> begin
                  let loc = lookup f_layout x in

                  let heap_addr = get_heap_addr !dataMovementInsnCount in
                  let insns = [
                    (Movq, [Reg R08; heap_addr]);
                    (Movq, [loc; Reg R08]);
                  ] in
                  (insns, Reg R08)
              end
              | Idx (id, i) -> begin
                  let idx_uid = build_idx_uid id (Int64.to_int i) in
                  let loc = lookup f_layout idx_uid in

                  let heap_addr = get_heap_addr !dataMovementInsnCount in
                  let insns = [
                    (Movq, [Reg R08; heap_addr]);
                    (Movq, [loc; Reg R08]);
                  ] in
                  (insns, Reg R08)
              end
              | _ -> failwith "Not a valid expression for If Statement with Bop conditional"
            in

            let (e2_insns, e2_op) = match e2.elt with
              | CInt x -> begin
                  let heap_addr = get_heap_addr !dataMovementInsnCount in
                  let insns = [
                    (Movq, [Reg R09; heap_addr]);
                    (Movq, [Imm (Lit x); Reg R09]);
                  ] in
                  (insns, Reg R09);
                end
              | Id x -> begin
                  let loc = lookup f_layout x in

                  let heap_addr = get_heap_addr !dataMovementInsnCount in
                  let insns = [
                    (Movq, [Reg R09; heap_addr]);
                    (Movq, [loc; Reg R09]);
                  ] in
                  (insns, Reg R09)
              end
              | _ -> failwith "Not a valid expression for If Statement with Bop conditional"
            in

            let dest_reg = Reg R15 in
            let reg_heap_addr = get_heap_addr !dataMovementInsnCount in
            let flag_heap_addr = get_heap_addr !dataMovementInsnCount in

            let flag_insns = [ 
              (Pushfq, []);
              (Movq, [dest_reg; reg_heap_addr]);
              (Popq, [dest_reg]);
              (Movq, [dest_reg; flag_heap_addr]);
            ] in

            let cnd_code = match bop with 
              | Gte -> X86.Ge
              | Gt  -> X86.Gt
              | Lte -> X86.Le
              | Lt  -> X86.Lt
              | Neq -> X86.Neq
              | Eq  -> X86.Eq
              | _ -> failwith "Not a valid binop for comparison"
            in

            let true_rax_heap_addr = get_heap_addr !dataMovementInsnCount in
            let true_heap_addr = get_heap_addr !dataMovementInsnCount in
            let false_rax_heap_addr = get_heap_addr !dataMovementInsnCount in
            let false_heap_addr = get_heap_addr !dataMovementInsnCount in
            let result_heap_addr = get_heap_addr !dataMovementInsnCount in

            let cmpq_insn = [
              (Cmpq, [e2_op; e1_op]);

              (* Saving Rip for true jmp and setting result *)
              (Movq, [Imm (Lit 1L); result_heap_addr]);
              (Movq, [Reg Rsi; true_rax_heap_addr]);
              (Leaq, [Ind3 (Lit (8L), Rip); Reg Rsi]);
              (Movq, [Reg Rsi; true_heap_addr]);

              (J cnd_code, [Imm (Lbl cnd_lbl)]);

              (* Saving Rip for false jmp and setting result *)
              (Movq, [Imm (Lit 0L); result_heap_addr]);
              (Movq, [Reg Rsi; false_rax_heap_addr]);
              (Leaq, [Ind3 (Lit (8L), Rip); Reg Rsi]);
              (Movq, [Reg Rsi; false_heap_addr]);

              (Jmp, [Imm (Lbl aftCnd_lbl)]);
            ] in

            e1_insns @ e2_insns @ flag_insns @ cmpq_insn
          end
        | _ -> failwith "Invalid exp for If statement"
        end
        in

        cmp_block b cnd_lbl (Some aftCnd_lbl);
        cur_main_blk_lbl := aftCnd_lbl;

        cnd_insns
      end
    | Array (p, e) -> begin
      (* NOTE: Since no elements, we only really need the f_layout initialization *)
      []
    end
    | Struct (p, elems) -> begin
      let id = match p.elt with
      | Var (_, id) -> id
      | _ -> failwith "Invalid syntax for Struct initialization"
      in

      let rec cmp_elem (elems: exp node list) (num: int) acc : X86.ins list = match elems with
      | [] -> acc
      | cur :: rest -> begin
          let idx_uid = build_idx_uid id num in
          let dest = lookup f_layout idx_uid in

          let (exp_insn, src) = cmp_exp cur.elt in
          let heap_addr_r15 = get_heap_addr !dataMovementInsnCount in
          let insns = exp_insn @ [
            (Movq, [Reg R15; heap_addr_r15]);
            (Movq, [src; Reg R15]);
            (Movq, [Reg R15; dest])
          ] in

          cmp_elem rest (num + 1) (acc @ insns)
        end 
      in

      cmp_elem elems 0 []
    end
  and

  cmp_insn_block (insns: X86.ins list) (lbl: string) (nxt_lbl: string option) =
    let block_insns = insns @ (
          match nxt_lbl with
            | Some nxt -> begin
                let found = append_to_blk_if_exists lbl [] in
                if not found then blks := !blks @ [(lbl, [])]; 

                let found = append_to_blk_if_exists nxt [] in
                if not found then blks := !blks @ [(nxt, [])]; 

                let rax_heap_addr = get_heap_addr !dataMovementInsnCount in
                let heap_addr = get_heap_addr !dataMovementInsnCount in
                [ 
                  (Movq, [Reg Rax; rax_heap_addr]);
                  (Leaq, [Ind3 (Lit (0L), Rip); Reg Rax]);
                  (Movq, [Reg Rax; heap_addr]);
                  (Jmp, [Imm (Lbl nxt)]); 
                ]
              end
            | None -> []
        ) in

        let found = append_to_blk_if_exists lbl block_insns in
        if not found then blks := !blks @ [(lbl, block_insns)]; 
  and

  (* Any other block *)
  cmp_block (block_stmt: stmt node list) (lbl: string) (nxt_lbl: string option) = 
    let insns = List.flatten (List.map (fun s -> cmp_stmt s.elt nxt_lbl) block_stmt) @ (
      match nxt_lbl with
        | Some nxt -> begin
            let found = append_to_blk_if_exists lbl [] in
            if not found then blks := !blks @ [(lbl, [])]; 

            let found = append_to_blk_if_exists nxt [] in
            if not found then blks := !blks @ [(nxt, [])]; 

            let rax_heap_addr = get_heap_addr !dataMovementInsnCount in
            let heap_addr = get_heap_addr !dataMovementInsnCount in
            [ 
              (Movq, [Reg Rax; rax_heap_addr]);
              (Leaq, [Ind3 (Lit (0L), Rip); Reg Rax]);
              (Movq, [Reg Rax; heap_addr]);
              (Jmp, [Imm (Lbl nxt)]); 
            ]
          end
        | None -> []
    ) in

    let found = append_to_blk_if_exists lbl insns in
    if not found then blks := !blks @ [(lbl, insns)]; 
  in
  
  let rec cmp_fdecl_block (block_stmt: stmt node list) = match block_stmt with
      | [] -> ()
      | cur :: rest -> begin
        cmp_block [cur] !cur_main_blk_lbl None;
        cmp_fdecl_block rest;
      end
  in 

  cmp_fdecl_block fdecl.body

(* ----------------------------------------------------------------  *)

let cmp_prog (elt: decl list) =
  let rec cmp (elt: decl list) = match elt with
    | [] -> ()
    | cur :: rest -> match cur with
      | Gfdecl cur_decl -> begin
          let f_layout = stack_layout cur_decl.elt.args cur_decl.elt.body in
          compile_fdecl cur_decl.elt f_layout;
          cmp rest
      end
  in 
  cmp elt

let get_compile_string (prog: decl list) : string list = 
  (* NOTE: At the start, store the address of the .bss Buff into a dedicated register, then use that whenever performing all the Ind3 operations *)
  let heap_addr_r11 = get_heap_addr !dataMovementInsnCount in
  let prologue = [
    (Leaq, [Ind3 (Lbl (heap_name), Rip); Reg Rbx]);
    (Movq, [Reg R11; heap_addr_r11]);
    (Movq, [Reg Rsp; Reg R11]);
  ] in 
  let found = append_to_blk_if_exists start_blk_lbl prologue in
  if not found then blks := !blks @ [(start_blk_lbl, prologue)]; 

  cmp_prog prog;

  let heap_addr = get_heap_addr !dataMovementInsnCount in
  let epilogue = [
    (Movq, [Reg Rax; heap_addr]);
    (Movq, [Imm (Lit (Int64.of_int 60)); Reg Rax]);
  ]
  in

  let found = append_to_blk_if_exists !cur_main_blk_lbl epilogue in
  if not found then blks := !blks @ [(!cur_main_blk_lbl, epilogue)]; 

  (* NOTE: .bss section for dynamic 'heap' allocation *)
  (* Size of the 'heap' should be 8B x no. of data movement instructions required *)
  (* Section .bss
        Buff: resq no_of_ins*)

  let prologue = [
    ".section .bss";
    ".comm " ^ heap_name ^ ", " ^ (string_of_int (dataSize * !dataMovementInsnCount));
    "";
    ".section .text";
    ".globl " ^ start_blk_lbl;
  ] in

  let lbl_header lbl = [
    "";
    Printf.sprintf "%s:" lbl;
  ] in

  let lbl_blk_str = ref [] in
  List.iter (fun (lbl, blk) -> begin
    let insns_str_list = List.map X86.string_of_ins blk in
    let cur_insns = 
      if insns_str_list = [] then ["jmp " ^ !cur_main_blk_lbl]
      else insns_str_list in
    lbl_blk_str := !lbl_blk_str @ lbl_header lbl @ cur_insns;

    if lbl = !cur_main_blk_lbl then lbl_blk_str := !lbl_blk_str @ ["syscall"]
  end) !blks;

  prologue @ !lbl_blk_str
