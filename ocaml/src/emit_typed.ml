(* emit_typed.ml — the FORKED typed-emit path (MIGRATION.md Phase 3).
   Renders a goal to the typed (Set-coded) encoding, to be checked against
   pp2lp.typed.Prelude.  The old `emit` path (pp_lp/translate/…) is untouched.

   This slice (3.1/3.2, goal side): render the goal STATEMENT for the
   quantifier-free fragment — logical connectives, ≤/=/strict-<, +/-/neg,
   ℤ/𝔹 literals, membership (typed ϵ), maplets (typed ↦), bool_of.  Binders
   (HT), function application / set operators, and the proof reconstruction are
   later slices; they raise [Unsupported] for now.  A goal the reconstruction
   can't type is dropped (no ι fallback). *)

open Syntax_pp
module T = Type_recon

exception Unsupported of string

(* var → its inferred Set code, from the reconstruction env *)
type env = (string * T.code) list

let rec render_exp (env : env) (e : exp) : string =
  match e with
  | Var ("TRUE" | "VRAI") -> "true"
  | Var ("FALSE" | "FAUX") -> "false"
  | Var s -> s
  | Nat n -> string_of_int n
  | BigNat s -> s
  | AOp (Add, a, b) -> "(" ^ render_exp env a ^ " + " ^ render_exp env b ^ ")"
  | AOp (Sub, a, b) -> "(" ^ render_exp env a ^ " + — " ^ render_exp env b ^ ")"
  | Neg a -> "(— " ^ render_exp env a ^ ")"
  | Maplet (a, b) -> "(" ^ render_exp env a ^ " ↦ " ^ render_exp env b ^ ")"
  | BoolOf p -> "(bool_of " ^ render_prd env p ^ ")"
  | App _ -> raise (Unsupported "function application (App)")
  | EApp _ -> raise (Unsupported "operator application (EApp)")
  | SetOp (n, _) -> raise (Unsupported ("set operator: " ^ n))
  | _ -> raise (Unsupported "exp construct not yet in typed emit")

(* membership tuple (x,y,z) — left-nested maplets, matching Type_recon's prod *)
and render_mem_elem (env : env) = function
  | [] -> raise (Unsupported "empty membership tuple")
  | e :: es ->
    List.fold_left
      (fun acc e -> "(" ^ acc ^ " ↦ " ^ render_exp env e ^ ")")
      (render_exp env e) es

and render_prd (env : env) (p : prd) : string =
  match p with
  | Lift (Var ("VRAI" | "TRUE")) -> "⊤"   (* propositional true  (cf. pp_lp) *)
  | Lift (Var ("FAUX" | "FALSE")) -> "⊥"  (* propositional false *)
  | Lift (Var s) -> s                      (* propositional atom *)
  | Lift e -> render_exp env e
  | Unary (Not, q) -> "(¬ " ^ render_prd env q ^ ")"
  | Unary (Instanciation, q) -> render_prd env q
  | Binary (And, a, b) -> "(" ^ render_prd env a ^ " ∧ " ^ render_prd env b ^ ")"
  | Binary (Or, a, b)  -> "(" ^ render_prd env a ^ " ∨ " ^ render_prd env b ^ ")"
  | Binary (Imp, a, b) -> "(" ^ render_prd env a ^ " ⇒ " ^ render_prd env b ^ ")"
  | Binary (Iff, a, b) -> "(" ^ render_prd env a ^ " ⇔ " ^ render_prd env b ^ ")"
  | Eq (a, b)  -> "(" ^ render_exp env a ^ " = " ^ render_exp env b ^ ")"
  | Leq (a, b) -> "(" ^ render_exp env a ^ " ≤ " ^ render_exp env b ^ ")"
  | Mem (es, e) ->
    "(" ^ render_mem_elem env es ^ " ϵ " ^ render_exp env e ^ ")"
  | Rel (n, _) -> raise (Unsupported ("predicate operator: " ^ n))
  | Bind _ -> raise (Unsupported "binder (HT) — later slice")

(* Render a goal as a typed `.lp` file body: the per-goal `Gn : Set` header, then
   the goal as a DECLARATION (`symbol name binders : π goal;`).  A declaration
   type-checks the goal term against the typed Prelude without the proof, which
   is exactly the goal-side walking skeleton.  Returns [None] if the goal is
   Unsupported (dropped, no ι path). *)
let emit_goal_decl (name : string) (goal : prd) : string option =
  match T.reconstruct goal with
  | T.Unsupported _ -> None
  | T.Typed env ->
    match (try Some (render_prd env goal) with Unsupported _ -> None) with
    | None -> None
    | Some body ->
      (* Prop-valued free vars (bare predicate atoms) bind as `(p : Prop)`;
         expression vars bind at their inferred code `(v : τ <code>)`. *)
      let prop_vars =
        Free_vars.SS.elements (Free_vars.free_vars_of_prd goal).prop_vars in
      let buf = Buffer.create 256 in
      Buffer.add_string buf "require open pp2lp.typed.Prelude;\n";
      List.iter (fun n -> Buffer.add_string buf (Printf.sprintf "symbol G%d : Set;\n" n))
        (T.givens (T.Typed env));
      Buffer.add_string buf (Printf.sprintf "symbol %s" name);
      List.iter (fun p -> Buffer.add_string buf (Printf.sprintf " (%s : Prop)" p)) prop_vars;
      List.iter (fun (v, c) ->
        Buffer.add_string buf (Printf.sprintf " (%s : τ %s)" v (T.string_of_code c)))
        env;
      Buffer.add_string buf (Printf.sprintf " : π %s;\n" body);
      Some (Buffer.contents buf)
