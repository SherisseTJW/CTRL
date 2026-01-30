open Unix
open Printf
open Codegen

exception PlatformError of string * string

let read_file (file: string) : string = 
  let channel = open_in file in
  let lines = ref[] in
  try while true; do
    lines := input_line channel :: !lines
  done; ""
  with End_of_file -> 
    close_in channel;
    String.concat "\n" (List.rev !lines)

let write_file (file: string) (out: string) = 
  let channel = open_out file in 
  fprintf channel "%s" out; 
  close_out channel

let parse_c_file (filename: string) =
  let program = read_file filename |>
                Lexing.from_string |>
                Parser.prog Lexer.token
  in program

(* let print_ast p = Printf.printf "\n\n%s\n\n" (Astlib.ml_string_of_prog p) *)
(* let print_file filename = Printf.printf "\n\n%s\n\n" (read_file filename) *)

let process_file (filename: string) =
  (* Printf.printf "Attempting to parse %s" (filename); *)
  (* print_file filename; *)

  let program = parse_c_file filename in
  (* Printf.printf "Finished parsing %s; Please view the ast below:" (filename); *)
  (* print_ast program; *)

  get_compile_string program

let write_prog (insns: X86.ins list) =
    print_endline "The resulting X86lite program is as follows: \n";
    List.iter (fun insn -> 
      let insn_string = X86.string_of_ins insn in
      print_endline insn_string
    ) insns

let get_insns_string (insns: X86.ins list) : string list = List.map X86.string_of_ins insns

let write_to_file (compile_string: string list) (out_filename: string) =
  let oc = open_out out_filename in
  List.iter (fun line ->
    Printf.fprintf oc "%s\n" line;
  ) compile_string;

