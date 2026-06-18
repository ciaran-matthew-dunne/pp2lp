(* Type reconstruction for the typed (Set-coded) encoding.

   Walks a PP predicate and assigns every free variable a B *Set code*,
   inferred from how the variable is used.  There is NO universal domain
   ([ι]) and no fallback: a construct the pass cannot yet type makes the
   WHOLE goal [Unsupported] (the caller drops it with the reason), it is
   never routed through a catch-all type.

   This is Phase 0.2 of MIGRATION.md.  The fragment it can type today:
   arithmetic ([+], [-], unary minus, literals, [≤], strict [<]),
   booleans ([bool(_)]), pairs ([↦]), membership ([x : S]), equality,
   set literals, integer ranges ([a..b]), [∪]/[∩], and [⊆].  Everything
   relational-with-direction (function application, inverse, image,
   restrictions), every uninterpreted operator, and comprehensions are
   deferred to [Unsupported] with a per-construct reason — see Phase 4.C,
   the set-theoretic crux. *)

(* A B type rendered as a Lambdapi Set code.  [Given n] is a per-goal
   abstract given set [Gn : Set] (the rigid default for a variable whose
   element type is never pinned down — a real Set code, not [ι]). *)
type code =
  | Int                       (* ℤ        — Stdlib.Z's [int]            *)
  | Bool                      (* BOOL     — Stdlib's [bool]             *)
  | Given of int              (* an abstract given set, numbered per goal *)
  | Prod of code * code       (* T × U    — [prod a b]                  *)
  | Pow of code               (* ℙ(T)     — [pow a]; a set of [T]s      *)

type result =
  | Typed of (string * code) list   (* every free var, resolved to a ground code,
                                       sorted by name *)
  | Unsupported of string           (* the reason the goal can't be fully typed *)

(** Reconstruct Set codes for the free variables of a goal predicate. *)
val reconstruct : Syntax_pp.prd -> result

(** Like [reconstruct], but also returns the inferred codes of every BOUND
    variable (sorted by name) — for the typed emitter's HT binder telescopes.
    Free and bound codes are resolved together (a shared unification variable
    grounds to the same given set).  The bound list is [[]] when [Unsupported]. *)
val reconstruct_full : Syntax_pp.prd -> result * (string * code) list

(** Render a code as its Lambdapi Set-code term:
    [Int]→["int"], [Bool]→["bool"], [Given n]→["Gn"],
    [Prod a b]→["(prod a b)"], [Pow a]→["(pow a)"]. *)
val string_of_code : code -> string

(** One-line rendering of a result (for the 0.3 coverage harness). *)
val string_of_result : result -> string

(** The distinct per-goal abstract given-set indices appearing in a result's
    codes, sorted: the [Gn : Set] declarations a typed goal header must emit
    (Phase 3.2).  [[]] when [Unsupported]. *)
val givens : result -> int list
