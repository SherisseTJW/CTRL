%{
open Ast

let loc (startpos:Lexing.position) (endpos:Lexing.position) (elt:'a) : 'a node =
  { elt ; loc=Range.mk_lex_range startpos endpos }

%}

/* Declare your tokens here. */
%token EOF
%token <float>  FLOAT
%token <int64>  INT
%token NULL
%token <string> IDENT
%token <string> UIDENT

%token TFLOAT   /* float */
%token TINT     /* int */
%token TBOOL    /* bool */
%token TVOID    /* void */
%token VAR      /* var */
%token RETURN   /* return */
%token FOR      /* for */
%token WHILE    /* while */
%token TRUE     /* true */
%token FALSE    /* false */
%token IF       /* if */
%token BREAK    /* break */

%token SEMI     /* ; */
%token PLUS     /* + */
%token DASH     /* - */
%token STAR     /* * */
%token EQ       /* = */
%token EQEQ     /* == */
%token LPAREN   /* ( */
%token RPAREN   /* ) */
%token LBRACKET /* [ */
%token RBRACKET /* ] */
%token LBRACE   /* { */
%token RBRACE   /* } */
%token COMMA    /* , */
%token BANGEQ   /* != */
%token PLUSPLUS /* ++ */
%token DASHDASH /* -- */
%token GT       /* > */
%token GTEQ     /* >= */
%token LT       /* < */
%token LTEQ     /* <= */
%token LOGAND   /* && */
%token LOGOR    /* || */
%token LOGXOR   /* ^ */
%token LOGNOT   /* ! */
%token LSHIFT   /* << */
%token RSHIFT   /* >> */


%left EQEQ BANGEQ
%left LT LTEQ GT GTEQ
%left LOGAND LOGOR LOGXOR
%left PLUS DASH
%left STAR
%nonassoc LOGNOT

/* ---------------------------------------------------------------------- */

%start prog
%start exp_top
%start stmt_top
%type <Ast.exp Ast.node> exp_top
%type <Ast.stmt Ast.node> stmt_top

%type <Ast.prog> prog
%type <Ast.exp Ast.node> exp
%type <Ast.stmt Ast.node> stmt
%type <Ast.block> block
%type <Ast.ty> ty
%%

exp_top:
  | e=exp EOF { e }

stmt_top:
  | s=stmt EOF { s }

prog:
  | p=list(decl) EOF  { p }

decl:
  | frtyp=ret_ty fname=IDENT LPAREN args=arglist RPAREN body=block
    { Gfdecl (loc $startpos $endpos { frtyp; fname; args; body }) }

arglist:
  | l=separated_list(COMMA, pair(ty,IDENT)) { l }
    
ty:
  | TFLOAT   { TFloat }
  | TINT   { TInt }
  | TBOOL   { TBool }
  | LPAREN t=ty RPAREN { t } 

%inline ret_ty:
  | TVOID  { RetVoid }
  | t=ty   { RetVal t }

%inline puop:
  | DASHDASH { DASHDASH }
  | PLUSPLUS { PLUSPLUS }

%inline bop:
  | PLUS      { Add }
  | DASH      { Sub }
  | STAR      { Mul }
  | EQEQ      { Eq } 
  | BANGEQ    { Neq }
  | LT        { Lt }
  | LTEQ      { Lte }
  | GT        { Gt }
  | GTEQ      { Gte }
  | LOGAND    { Logand }
  | LOGOR     { Logor }
  | LOGXOR    { Logxor }
  | LSHIFT    { Lshift }
  | RSHIFT    { Rshift }

%inline uop:
  | DASH    { Neg }
  | LOGNOT  { Lognot }

lhs:  
  | id=IDENT                 { loc $startpos $endpos @@ Id id }
  | t=ty id=IDENT            { loc $startpos $endpos @@ Var (t, id) }
  | id=IDENT LBRACKET i=INT RBRACKET { loc $startpos $endpos @@ Idx (id, i) }

exp:
  | TRUE                { loc $startpos $endpos @@ CBool true }
  | FALSE               { loc $startpos $endpos @@ CBool false }
  | id=IDENT            { loc $startpos $endpos @@ Id id }
  | f=FLOAT               { loc $startpos $endpos @@ CFloat f }
  | i=INT               { loc $startpos $endpos @@ CInt i }
  | e1=exp b=bop e2=exp { loc $startpos $endpos @@ Bop (b, e1, e2) }
  | u=uop e=exp         { loc $startpos $endpos @@ Uop (u, e) }
  | id=IDENT LBRACKET i=INT RBRACKET { loc $startpos $endpos @@ Idx (id, i) }
  | LPAREN e=exp RPAREN { e } 

vdecl:
  | TINT id=IDENT EQ init=exp { (id, init) }

stmt: 
  | p=lhs EQ e=exp      { loc $startpos $endpos @@ Assn(p,e) }
  | p=lhs EQ e=exp SEMI { loc $startpos $endpos @@ Assn(p,e) }
  | p=lhs LBRACKET RBRACKET EQ LBRACE elems=separated_list(COMMA, exp) RBRACE SEMI { loc $startpos $endpos @@ Struct(p, elems) }
  | p=lhs LBRACKET e=exp RBRACKET SEMI { loc $startpos $endpos @@ Array(p, e) }
  | RETURN SEMI         { loc $startpos $endpos @@ Ret(None) }
  | RETURN e=exp SEMI   { loc $startpos $endpos @@ Ret(Some e) }
  | FOR LPAREN ds=vdecl SEMI e=exp SEMI s=stmt RPAREN b=block
                        { loc $startpos $endpos @@ For(ds,e,s,b) } 
  | WHILE LPAREN e=exp RPAREN b=block { loc $startpos $endpos @@ While(e, b) }
  | IF LPAREN e=exp RPAREN b=block { loc $startpos $endpos @@ If(e, b) }
  | BREAK SEMI { loc $startpos $endpos @@ Break }

block:
  | LBRACE stmts=list(stmt) RBRACE { stmts }

