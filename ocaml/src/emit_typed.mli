(* The FORKED typed-emit path (MIGRATION.md Phase 3): renders a goal to the typed
   (Set-coded) encoding, checked against pp2lp.typed.Prelude.  The old `emit` path
   is untouched.  See emit_typed.ml for the current (goal-side) scope. *)

(** Render a goal as a typed `.lp` body: the per-goal [Gn : Set] header plus the
    goal as a [symbol name binders : π goal;] DECLARATION (the goal-side walking
    skeleton — type-checks the goal term, no proof yet).  [None] if the goal is
    Unsupported (dropped — no ι fallback). *)
val emit_goal_decl : string -> Syntax_pp.prd -> string option

(** Render a full typed proof: the typed goal + the (reused) proof term rendered
    through the typed Lp_tree backend, against pp2lp.typed.Rules.  Works today for
    encoding-agnostic proof terms (propositional + simple); non-propositional
    proofs (Tau_i→HT, typing-evidence drop, from_int→native) are the 3.5b–e work.
    [None] if Unsupported or the proof term hits an unhandled construct. *)
val emit_symbol : string -> Syntax_pp.prd -> Proof_tree.pp_tree -> string option
