(* emit_typed.ml — the FORKED typed-emit path (MIGRATION.md Phase 3).
   Renders goals AND proofs to the typed (Set-coded) encoding, checked against
   pp2lp.typed.Rules.  The old `emit` path (pp_lp/translate/emit_lp) is untouched.

   Goal side (3.2, done): the typed goal STATEMENT renderer — quantifier-free
   fragment + HT binders.  Proof side (3.5): emit_symbol reuses Translate's proof
   TERM and renders it with a typed Lp_tree backend (3.5a hook).  This works today
   for proofs whose terms are encoding-agnostic (propositional + simple); the
   non-propositional cases (Tau_i→HT telescopes, typing-evidence drop, from_int→
   native ℤ, Tuple→HT) are the remaining 3.5b–e work.  A goal the reconstruction
   can't type, or whose term hits an unhandled construct, is dropped (no ι path). *)

open Syntax_pp
module T = Type_recon

exception Unsupported of string

(* ℕ index as a `+1`-tower over `_0` (the file is ℤ-global, so a bare `0` is ℤ;
   hprj needs a genuine ℕ). *)
let rec nat_lit k = if k <= 0 then "_0" else "(+1 " ^ nat_lit (k - 1) ^ ")"

(* A PP variable as an LP identifier: wrap non-simple names (`x$6`) in `{|…|}`. *)
let lp_name s = if Pp_lp.is_simple_ident s then s else "{|" ^ s ^ "|}"

(* The binder env is Pp_lp.proj_env (shared with the proof term's Pred/Exp):
   [Proj (k, v)] renders `(hprj <k> v)`, [Alias name] the bare name. *)

let rec render_exp (bcodes : (string * T.code) list) (env : Pp_lp.proj_env) (e : exp) : string =
  match e with
  | Var ("TRUE" | "VRAI") -> "true"
  | Var ("FALSE" | "FAUX") -> "false"
  | Var s ->
    (match List.assoc_opt s env with
     | Some (Pp_lp.Proj (k, v)) -> "(hprj " ^ nat_lit k ^ " " ^ v ^ ")"
     | Some (Pp_lp.Alias name) -> lp_name name
     | None -> lp_name s)
  | Nat n -> string_of_int n
  | BigNat s -> s
  | AOp (Add, a, b) -> "(" ^ render_exp bcodes env a ^ " + " ^ render_exp bcodes env b ^ ")"
  | AOp (Sub, a, b) -> "(" ^ render_exp bcodes env a ^ " + — " ^ render_exp bcodes env b ^ ")"
  | Neg a -> "(— " ^ render_exp bcodes env a ^ ")"
  | Maplet (a, b) -> "(" ^ render_exp bcodes env a ^ " ↦ " ^ render_exp bcodes env b ^ ")"
  | BoolOf p -> "(bool_of " ^ render_prd bcodes env p ^ ")"
  | App _ -> raise (Unsupported "function application (App)")
  | EApp _ -> raise (Unsupported "operator application (EApp)")
  | SetOp (n, _) -> raise (Unsupported ("set operator: " ^ n))
  | _ -> raise (Unsupported "exp construct not yet in typed emit")

and render_mem_elem bcodes env = function
  | [] -> raise (Unsupported "empty membership tuple")
  | e :: es ->
    List.fold_left (fun acc e -> "(" ^ acc ^ " ↦ " ^ render_exp bcodes env e ^ ")")
      (render_exp bcodes env e) es

and render_prd (bcodes : (string * T.code) list) (env : Pp_lp.proj_env) (p : prd) : string =
  match p with
  | Lift (Var ("VRAI" | "TRUE")) -> "⊤"
  | Lift (Var ("FAUX" | "FALSE")) -> "⊥"
  | Lift (Var s) when not (List.mem_assoc s env) -> lp_name s  (* prop atom *)
  | Lift e -> render_exp bcodes env e
  | Unary (Not, q) -> "(¬ " ^ render_prd bcodes env q ^ ")"
  | Unary (Instanciation, q) -> render_prd bcodes env q
  | Binary (And, _, _) ->
    (* PP conjunction is the snoc-list ⋀ (∎ ∷ …) the AND rules operate on, NOT a
       native ∧; conj_children_left splits the left spine (cf. pp_lp). *)
    let elts = Pp_lp.conj_children_left p in
    "(⋀ (∎" ^ String.concat "" (List.map (fun e -> " ∷ " ^ render_prd bcodes env e) elts) ^ "))"
  | Binary (Or, a, b)  -> "(" ^ render_prd bcodes env a ^ " ∨ " ^ render_prd bcodes env b ^ ")"
  | Binary (Imp, a, b) -> "(" ^ render_prd bcodes env a ^ " ⇒ " ^ render_prd bcodes env b ^ ")"
  | Binary (Iff, a, b) -> "(" ^ render_prd bcodes env a ^ " ⇔ " ^ render_prd bcodes env b ^ ")"
  | Eq (a, b)  -> "(" ^ render_exp bcodes env a ^ " = " ^ render_exp bcodes env b ^ ")"
  | Leq (a, b) -> "(" ^ render_exp bcodes env a ^ " ≤ " ^ render_exp bcodes env b ^ ")"
  | Mem (es, e) -> "(" ^ render_mem_elem bcodes env es ^ " ϵ " ^ render_exp bcodes env e ^ ")"
  | Rel (n, _) -> raise (Unsupported ("predicate operator: " ^ n))
  | Bind (binder, xs, body) ->
    let qsym = match binder with
      | Bang -> "`!!h" | Forall -> "`♢h" | Forall2 -> "`♡h" | Exists -> "`??h" in
    let v = lp_name (match xs with x :: _ -> x ^ "_t" | [] -> "v") in
    let bound_code x = match List.assoc_opt x bcodes with
      | Some c -> c | None -> raise (Unsupported ("binder variable " ^ x ^ " untyped")) in
    let codes = List.map bound_code xs in
    let tele = "◇" ^ String.concat ""
      (List.rev_map (fun c -> " ⊙ " ^ T.string_of_code c) codes) in
    let env' = List.mapi (fun k x -> (x, Pp_lp.Proj (k, v))) xs @ env in
    "(" ^ qsym ^ " " ^ v ^ " : HT (" ^ tele ^ "), " ^ render_prd bcodes env' body ^ ")"

(* The given-set header + goal binders shared by emit_goal_decl / emit_symbol. *)
let goal_header ?(kw = "") (env : (string * T.code) list)
    (bcodes : (string * T.code) list) (goal : prd) (name : string) (buf : Buffer.t) =
  let prop_vars = Free_vars.SS.elements (Free_vars.free_vars_of_prd goal).prop_vars in
  (* The per-goal abstract given sets are plain declarations (never opaque); only
     the goal symbol itself takes [kw] (e.g. "opaque "). *)
  List.iter (fun n -> Buffer.add_string buf (Printf.sprintf "symbol G%d : Set;\n" n))
    (T.givens (T.Typed (env @ bcodes)));
  Buffer.add_string buf (Printf.sprintf "%ssymbol %s" kw name);
  List.iter (fun p -> Buffer.add_string buf (Printf.sprintf " (%s : Prop)" (lp_name p))) prop_vars;
  List.iter (fun (v, c) ->
    Buffer.add_string buf (Printf.sprintf " (%s : τ %s)" (lp_name v) (T.string_of_code c))) env;
  prop_vars

(* Goal STATEMENT as a declaration (goal-side walking skeleton; no proof). *)
let emit_goal_decl (name : string) (goal : prd) : string option =
  match T.reconstruct_full goal with
  | T.Unsupported _, _ -> None
  | T.Typed env, bcodes ->
    match (try Some (render_prd bcodes [] goal) with Unsupported _ -> None) with
    | None -> None
    | Some body ->
      let buf = Buffer.create 256 in
      Buffer.add_string buf "require open pp2lp.typed.Prelude;\n";
      ignore (goal_header env bcodes goal name buf);
      Buffer.add_string buf (Printf.sprintf " : π %s;\n" body);
      Some (Buffer.contents buf)

(* The typed Lp_tree backend: render the proof term's Pred/Exp leaves typed.
   `bk_tau` is a placeholder ("τ ι") — proof binders (Tau_i) need the HT telescope
   (3.5c), so non-propositional binder proofs still fail; propositional/simple
   proofs (no Tau_i) render correctly. *)
let typed_backend (bcodes : (string * T.code) list) : Lp_tree.backend = {
  Lp_tree.bk_prd = (fun buf env p -> Buffer.add_string buf (render_prd bcodes env p));
  Lp_tree.bk_exp = (fun buf env e -> Buffer.add_string buf (render_exp bcodes env e));
  Lp_tree.bk_tau = "\xcf\x84 \xce\xb9";  (* τ ι — placeholder; see 3.5c *)
}

(* Full typed proof: typed goal + the (reused) proof term rendered typed.  Works
   today for encoding-agnostic proof terms (propositional + simple); the rest is
   3.5b–e.  [None] if Unsupported / the term hits an unhandled construct. *)
let emit_symbol (name : string) (goal : prd) (tree : Proof_tree.pp_tree) : string option =
  match T.reconstruct_full goal with
  | T.Unsupported _, _ -> None
  | T.Typed env, bcodes ->
    try
      let body = render_prd bcodes [] goal in
      (* typed: no ϵINT/ϵBOOL typing premises (drop them — pass no int_free_vars) *)
      let lp_tree, _bt, _it = Translate.translate ~int_free_vars:Free_vars.SS.empty tree in
      let proof = Buffer.create 1024 in
      Lp_tree.pp ~backend:(typed_backend bcodes) ~pad:"  " proof lp_tree;
      let buf = Buffer.create 2048 in
      Buffer.add_string buf "require open pp2lp.typed.Rules;\n\n";
      let prop_vars = goal_header ~kw:"opaque " env bcodes goal name buf in
      Buffer.add_string buf (Printf.sprintf " :\n  π %s ≔\nbegin\n" body);
      let params = prop_vars @ List.map (fun (v, _) -> v) env in
      if params <> [] then
        Buffer.add_string buf
          (Printf.sprintf "  assume %s;\n" (String.concat " " (List.map lp_name params)));
      Buffer.add_buffer buf proof;
      Buffer.add_string buf "\nend;\n";
      Some (Buffer.contents buf)
    with Unsupported _ -> None
