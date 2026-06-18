(* emit_typed.ml — the FORKED typed-emit path (MIGRATION.md Phase 3).
   Renders a goal to the typed (Set-coded) encoding, to be checked against
   pp2lp.typed.Prelude.  The old `emit` path (pp_lp/translate/…) is untouched.

   This slice (3.2, goal side): render the goal STATEMENT — the quantifier-free
   fragment (logical connectives, ≤/=, +/-/neg, ℤ/𝔹 literals, membership/ϵ,
   maplets/↦, bool_of) PLUS HT binders (Bind → !!h/♢h/♡h/??h over a telescope,
   bound vars projected with hprj).  Function application / set operators and the
   proof reconstruction are later slices; they raise [Unsupported].  A goal the
   reconstruction can't type is dropped (no ι fallback). *)

open Syntax_pp
module T = Type_recon

exception Unsupported of string

(* ℕ index as a `+1`-tower over `_0` (the file is ℤ-global, so bare `0` is ℤ;
   hprj needs a genuine ℕ). *)
let rec nat_lit k = if k <= 0 then "_0" else "(+1 " ^ nat_lit (k - 1) ^ ")"

(* A PP variable as an LP identifier: wrap non-simple names (e.g. `x$6`) in
   `{|…|}`, matching pp_lp.pp_ident. *)
let lp_name s = if Pp_lp.is_simple_ident s then s else "{|" ^ s ^ "|}"

(* bound var → (slot, HT-variable name): renders as `(hprj <slot> v)` *)
type proj = (string * (int * string)) list

(* Render a goal body.  [bcodes] are the bound-variable codes (from
   reconstruct_full), used to build HT telescopes; [proj] threads the in-scope
   binder projections. *)
let render_goal_body (bcodes : (string * T.code) list) (goal : prd) : string =
  let bound_code x =
    match List.assoc_opt x bcodes with
    | Some c -> c
    | None -> raise (Unsupported ("binder variable " ^ x ^ " untyped")) in
  let rec rexp (proj : proj) (e : exp) : string =
    match e with
    | Var ("TRUE" | "VRAI") -> "true"
    | Var ("FALSE" | "FAUX") -> "false"
    | Var s ->
      (match List.assoc_opt s proj with
       | Some (k, v) -> "(hprj " ^ nat_lit k ^ " " ^ v ^ ")"
       | None -> lp_name s)
    | Nat n -> string_of_int n
    | BigNat s -> s
    | AOp (Add, a, b) -> "(" ^ rexp proj a ^ " + " ^ rexp proj b ^ ")"
    | AOp (Sub, a, b) -> "(" ^ rexp proj a ^ " + — " ^ rexp proj b ^ ")"
    | Neg a -> "(— " ^ rexp proj a ^ ")"
    | Maplet (a, b) -> "(" ^ rexp proj a ^ " ↦ " ^ rexp proj b ^ ")"
    | BoolOf p -> "(bool_of " ^ rprd proj p ^ ")"
    | App _ -> raise (Unsupported "function application (App)")
    | EApp _ -> raise (Unsupported "operator application (EApp)")
    | SetOp (n, _) -> raise (Unsupported ("set operator: " ^ n))
    | _ -> raise (Unsupported "exp construct not yet in typed emit")
  (* membership tuple (x,y,z) — left-nested maplets, matching Type_recon's prod *)
  and rmem (proj : proj) = function
    | [] -> raise (Unsupported "empty membership tuple")
    | e :: es ->
      List.fold_left (fun acc e -> "(" ^ acc ^ " ↦ " ^ rexp proj e ^ ")")
        (rexp proj e) es
  and rprd (proj : proj) (p : prd) : string =
    match p with
    | Lift (Var ("VRAI" | "TRUE")) -> "⊤"
    | Lift (Var ("FAUX" | "FALSE")) -> "⊥"
    | Lift (Var s) when not (List.mem_assoc s proj) -> lp_name s  (* prop atom *)
    | Lift e -> rexp proj e
    | Unary (Not, q) -> "(¬ " ^ rprd proj q ^ ")"
    | Unary (Instanciation, q) -> rprd proj q
    | Binary (And, a, b) -> "(" ^ rprd proj a ^ " ∧ " ^ rprd proj b ^ ")"
    | Binary (Or, a, b)  -> "(" ^ rprd proj a ^ " ∨ " ^ rprd proj b ^ ")"
    | Binary (Imp, a, b) -> "(" ^ rprd proj a ^ " ⇒ " ^ rprd proj b ^ ")"
    | Binary (Iff, a, b) -> "(" ^ rprd proj a ^ " ⇔ " ^ rprd proj b ^ ")"
    | Eq (a, b)  -> "(" ^ rexp proj a ^ " = " ^ rexp proj b ^ ")"
    | Leq (a, b) -> "(" ^ rexp proj a ^ " ≤ " ^ rexp proj b ^ ")"
    | Mem (es, e) -> "(" ^ rmem proj es ^ " ϵ " ^ rexp proj e ^ ")"
    | Rel (n, _) -> raise (Unsupported ("predicate operator: " ^ n))
    | Bind (binder, xs, body) ->
      let qsym = match binder with
        | Bang -> "`!!h" | Forall -> "`♢h" | Forall2 -> "`♡h" | Exists -> "`??h" in
      let v = lp_name (match xs with x :: _ -> x ^ "_t" | [] -> "v") in
      (* telescope: code_at k must be the k-th bound var's code, and code_at 0 is
         the rightmost slot — so append the codes in REVERSE binder order. *)
      let codes = List.map bound_code xs in
      let tele = "◇" ^ String.concat ""
        (List.rev_map (fun c -> " ⊙ " ^ T.string_of_code c) codes) in
      let proj' = List.mapi (fun k x -> (x, (k, v))) xs @ proj in
      "(" ^ qsym ^ " " ^ v ^ " : HT (" ^ tele ^ "), " ^ rprd proj' body ^ ")"
  in
  rprd [] goal

(* Render a goal as a typed `.lp` file body: the per-goal `Gn : Set` header, then
   the goal as a DECLARATION (`symbol name binders : π goal;`), which type-checks
   the goal term against the typed Prelude without the proof (goal-side walking
   skeleton).  [None] if the goal is Unsupported (dropped — no ι path). *)
let emit_goal_decl (name : string) (goal : prd) : string option =
  match T.reconstruct_full goal with
  | T.Unsupported _, _ -> None
  | T.Typed env, bcodes ->
    match (try Some (render_goal_body bcodes goal) with Unsupported _ -> None) with
    | None -> None
    | Some body ->
      let prop_vars =
        Free_vars.SS.elements (Free_vars.free_vars_of_prd goal).prop_vars in
      let buf = Buffer.create 256 in
      Buffer.add_string buf "require open pp2lp.typed.Prelude;\n";
      (* givens from BOTH the free env and the bound-var codes (HT telescopes) *)
      List.iter (fun n -> Buffer.add_string buf (Printf.sprintf "symbol G%d : Set;\n" n))
        (T.givens (T.Typed (env @ bcodes)));
      Buffer.add_string buf (Printf.sprintf "symbol %s" name);
      List.iter (fun p -> Buffer.add_string buf (Printf.sprintf " (%s : Prop)" (lp_name p))) prop_vars;
      List.iter (fun (v, c) ->
        Buffer.add_string buf (Printf.sprintf " (%s : τ %s)" (lp_name v) (T.string_of_code c)))
        env;
      Buffer.add_string buf (Printf.sprintf " : π %s;\n" body);
      Some (Buffer.contents buf)
