(* Read one `.replay` file → emit the Lambdapi proof symbol.  Returns the
   source text and the (emitted line → provenance) map for the CLI's
   error→rule lookup. *)

val reconstruct_symbol : string -> string * (int * Lp_tree.prov) list

(** Parse a `.replay` file and return its goal predicate (the flattened root
    sequent conclusion) — the same goal [reconstruct_symbol] emits.  Used by the
    type-reconstruction coverage harness (MIGRATION.md 0.3). *)
val goal_of_replay : string -> Syntax_pp.prd

(** Parse a `.replay` file and return both the (flattened) goal and the proof
    tree — for the typed-emit path (MIGRATION.md 3.5, [Emit_typed.emit_symbol]). *)
val goal_and_tree_of_replay : string -> Syntax_pp.prd * Proof_tree.pp_tree
