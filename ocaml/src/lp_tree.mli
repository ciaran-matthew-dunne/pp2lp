(* Lambdapi tactic-script AST and its pretty-printer.  The generated `.lp`
   carries no comments; provenance is recorded out-of-band via the [sink]
   so the CLI can map an error line back to the rule that produced it.

   Terms are fully structured — there is no string escape hatch.  A PP
   formula argument is carried as [Pred]/[Exp] together with the projection
   environment ([proj_env]) it must be rendered under, and is turned into
   Lambdapi concrete syntax by [Pp_lp] at print time, not before. *)

(* How a PP variable bound by an enclosing compound (n-ary) binder renders —
   [Pp_lp.proj_binding] re-exported with its constructors so proof-side env
   builders can write [Proj]/[Alias].  [Proj (slot, tuple-var)] → `prj slot
   tuple-var` (proof context); [Alias name] → the `let`-bound identifier [name]
   (goal statement). *)
type proj_binding = Pp_lp.proj_binding =
  | Proj of int * string
  | Alias of string
type proj_env = Pp_lp.proj_env

(* `Pi_pred` annotates a λ-binder with `π (<pred>)` — pins the bound proof's
   type when a metavariable-headed application would leave it undetermined. *)
type binder_ty = Tau_i | Pi_pred of proj_env * Syntax_pp.prd

type term =
  | Hole
  | Name of string                    (* an LP identifier *)
  | App of term * term list           (* application (f a b …), parenthesised *)
  | Expl of term                      (* @t — pass implicit arguments explicitly *)
  | Lambda of string * binder_ty option * term
  | Eq of term * term                 (* LP-level equality a = b *)
  | Pred of proj_env * Syntax_pp.prd  (* a PP predicate, LP-encoded at print time *)
  | Exp of proj_env * Syntax_pp.exp   (* a PP expression, LP-encoded at print time *)

(* Where an emitted tactic came from in the replay: the PP [rule], its
   1-indexed [replay_line], and the [goal] PP saw (its annotation). *)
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
  | Commented of prov * t

(* Rendering backend: how the encoding-specific leaves print — a PP predicate /
   expression carried in [Pred]/[Exp], and the [Tau_i] binder type.  The default
   [pp_lp_backend] is the uni-typed τ ι rendering (via [Pp_lp]); the typed-emit
   path supplies its own.  The proof-term STRUCTURE is shared; only this varies. *)
type backend = {
  bk_prd : Buffer.t -> proj_env -> Syntax_pp.prd -> unit;
  bk_exp : Buffer.t -> proj_env -> Syntax_pp.exp -> unit;
  bk_tau : string;  (* the [Tau_i] binder type, e.g. "τ ι" *)
}

val pp_lp_backend : backend

(* Render [t] into [buf].  [backend] selects the encoding (default: τ ι / pp_lp).
   [pad] indents every line; [lead_pad] overrides the first line's indent (callers
   inside `{ … }` pass ""); [sink], when given, collects (emitted 1-based line,
   provenance) for each [Commented] node — no comment is written into the output. *)
val pp :
  ?backend:backend ->
  ?pad:string -> ?lead_pad:string -> ?sink:(int * prov) list ref ->
  Buffer.t -> t -> unit
