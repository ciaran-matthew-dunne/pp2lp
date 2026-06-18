(* How a PP variable bound by an enclosing compound (n-ary) binder renders —
   defined in [Pp_lp] (the rendering layer) and re-exported here, with its
   constructors, so proof-side modules building envs can say [L.Proj]/[L.Alias].
   [Proj (slot, tuple-var)] renders `prj slot tuple-var` (proof context, where
   the binder introduced a `Tuple n` value assumed under [tuple-var]); [Alias
   name] renders the bare identifier [name] (goal statement, where the binder
   body opens with `let name ≔ (prj slot …) in` lines — see
   [Pp_lp.binder_header]).  Carried on [Pred]/[Exp] so the formula is rendered
   the right way at print time, not pre-rendered to a string. *)
type proj_binding = Pp_lp.proj_binding =
  | Proj of int * string
  | Alias of string
type proj_env = Pp_lp.proj_env

(* `Pi_pred` annotates a λ-binder with `π (<pred>)` — used when the bound
   proof's type must be pinned explicitly (a metavariable-headed application
   would otherwise leave the subgoal's type undetermined, e.g. EGALITE's
   `refine (λ k : π G, k ev…) _`). *)
type binder_ty = Tau_i | Pi_pred of proj_env * Syntax_pp.prd

(* A Lambdapi term argument.  Fully structured — there is no string escape
   hatch.  A PP formula is carried as [Pred]/[Exp] with its [proj_env] and
   handed to [Pp_lp] only when the printer runs. *)
type term =
  | Hole
  | Name of string                    (* an LP identifier *)
  | App of term * term list           (* application (f a b …), parenthesised *)
  | Expl of term                      (* @t — pass implicit arguments explicitly *)
  | Lambda of string * binder_ty option * term
  | Eq of term * term                 (* LP-level equality a = b *)
  | Pred of proj_env * Syntax_pp.prd  (* a PP predicate, LP-encoded at print time *)
  | Exp of proj_env * Syntax_pp.exp   (* a PP expression, LP-encoded at print time *)

(* Provenance: where an emitted tactic came from in the replay.
   `rule` is the PP rule, `replay_line` its 1-indexed line in the
   .replay file, `goal` the per-rule annotation (the goal PP saw).
   Carried by [Commented]; the pretty-printer records the emitted line of
   each into a sink so the CLI can build a side-channel line→rule map.
   No comments are written into the generated Lambdapi. *)
type prov = { rule : string; replay_line : int; goal : string }

type tactic =
  | Refine of term * term list        (* refine head args — head is [Name]/[Expl] *)
  | Rewrite of { try_ : bool; rtl : bool; name : string }

type t =
  | Step of tactic
  | Then of tactic * t
  | Assume of string * t
  | Assume_then of tactic * string * t
  | Branches of tactic * t * t
  (* Attach provenance to the first emitted line of the wrapped script.
     Exactly one per proof-tree node (its primary tactic). *)
  | Commented of prov * t

(* Rendering backend: how the encoding-specific leaves (a PP predicate / expression
   carried in [Pred]/[Exp], and the [Tau_i] binder type) are printed.  The default
   [pp_lp_backend] is the uni-typed τ ι rendering (pp_lp); the typed-emit path
   supplies its own.  Parameterising here keeps the proof-term STRUCTURE shared
   while the term rendering varies by encoding (MIGRATION.md 3.5a). *)
type backend = {
  bk_prd : Buffer.t -> proj_env -> Syntax_pp.prd -> unit;
  bk_exp : Buffer.t -> proj_env -> Syntax_pp.exp -> unit;
  bk_tau : string;  (* the [Tau_i] binder type, e.g. "τ ι" *)
}

let pp_lp_backend = {
  bk_prd = (fun buf env p -> Pp_lp.pp_prd ~env buf p);
  bk_exp = (fun buf env e -> Pp_lp.pp_exp ~env buf e);
  bk_tau = "\xcf\x84 \xce\xb9";  (* τ ι *)
}

let pp_binder_ty bk buf = function
  | Tau_i -> Buffer.add_string buf bk.bk_tau
  | Pi_pred (env, p) ->
    Buffer.add_string buf "\xcf\x80 ("; (* π *)
    bk.bk_prd buf env p;
    Buffer.add_char buf ')'

let rec pp_term bk buf = function
  | Hole -> Buffer.add_char buf '_'
  | Name name -> Buffer.add_string buf name
  | App (head, args) ->
    Buffer.add_char buf '(';
    pp_term bk buf head;
    List.iter (fun arg ->
      Buffer.add_char buf ' ';
      pp_term bk buf arg) args;
    Buffer.add_char buf ')'
  | Expl t ->
    Buffer.add_char buf '@';
    pp_term bk buf t
  | Lambda (name, ty, body) ->
    Buffer.add_string buf "(\xce\xbb "; (* λ *)
    Buffer.add_string buf name;
    (match ty with
     | None -> ()
     | Some ty ->
       Buffer.add_string buf " : ";
       pp_binder_ty bk buf ty);
    Buffer.add_string buf ", ";
    pp_term bk buf body;
    Buffer.add_char buf ')'
  | Eq (a, b) ->
    Buffer.add_char buf '(';
    pp_term bk buf a;
    Buffer.add_string buf " = ";
    pp_term bk buf b;
    Buffer.add_char buf ')'
  | Pred (env, p) ->
    Buffer.add_char buf '(';
    bk.bk_prd buf env p;
    Buffer.add_char buf ')'
  | Exp (env, e) ->
    Buffer.add_char buf '(';
    bk.bk_exp buf env e;
    Buffer.add_char buf ')'

let pp_tactic bk buf = function
  | Refine (head, args) ->
    Buffer.add_string buf "refine ";
    pp_term bk buf head;
    List.iter (fun arg ->
      Buffer.add_char buf ' ';
      pp_term bk buf arg) args
  | Rewrite { try_; rtl; name } ->
    if try_ then Buffer.add_string buf "try ";
    Buffer.add_string buf "rewrite ";
    if rtl then Buffer.add_string buf "left ";
    Buffer.add_string buf name

let count_nl s =
  let n = ref 0 in
  String.iter (fun c -> if c = '\n' then incr n) s;
  !n

(* `lead_pad` is written before the first line; subsequent lines use `pad`.
   Inside `{ ... }`, callers pass `lead_pad = ""` so the first tactic sits
   flush against the brace.  `sink`, when given, collects `(emitted 1-based
   line, provenance)` for each [Commented] node so the CLI can build a
   side-channel line→rule map — NO comments are written into the output. *)
let rec pp ?(backend = pp_lp_backend) ?(pad = "") ?lead_pad ?sink buf t =
  let lead_pad = match lead_pad with Some s -> s | None -> pad in
  match t with
  | Step tactic ->
    Buffer.add_string buf lead_pad;
    pp_tactic backend buf tactic
  | Then (tactic, next) ->
    Buffer.add_string buf lead_pad;
    pp_tactic backend buf tactic;
    Buffer.add_string buf ";\n";
    pp ~backend ~pad ?sink buf next
  | Assume (name, next) ->
    Buffer.add_string buf lead_pad;
    Buffer.add_string buf "assume ";
    Buffer.add_string buf name;
    Buffer.add_string buf ";\n";
    pp ~backend ~pad ?sink buf next
  | Assume_then (tactic, name, next) ->
    Buffer.add_string buf lead_pad;
    pp_tactic backend buf tactic;
    Buffer.add_string buf ";\n";
    Buffer.add_string buf pad;
    Buffer.add_string buf "assume ";
    Buffer.add_string buf name;
    Buffer.add_string buf ";\n";
    pp ~backend ~pad ?sink buf next
  | Branches (tactic, left, right) ->
    Buffer.add_string buf lead_pad;
    pp_tactic backend buf tactic;
    Buffer.add_char buf '\n';
    let inner = pad ^ "  " in
    Buffer.add_string buf pad;
    Buffer.add_string buf "{ ";
    pp ~backend ~pad:inner ~lead_pad:"" ?sink buf left;
    Buffer.add_string buf " }\n";
    Buffer.add_string buf pad;
    Buffer.add_string buf "{ ";
    pp ~backend ~pad:inner ~lead_pad:"" ?sink buf right;
    Buffer.add_string buf " }"
  | Commented (prov, inner) ->
    (* Record where this node's primary tactic lands (1-based line in `buf`),
       then render the tactic plainly — no comment in the output. *)
    (match sink with
     | Some s -> s := (1 + count_nl (Buffer.contents buf), prov) :: !s
     | None -> ());
    pp ~backend ~pad ~lead_pad ?sink buf inner
