(* The FORKED typed-emit path (MIGRATION.md Phase 3): renders a goal to the typed
   (Set-coded) encoding, checked against pp2lp.typed.Prelude.  The old `emit` path
   is untouched.  See emit_typed.ml for the current (goal-side) scope. *)

(** Render a goal as a typed `.lp` body: the per-goal [Gn : Set] header plus the
    goal as a [symbol name binders : π goal;] DECLARATION (the goal-side walking
    skeleton — type-checks the goal term, no proof yet).  [None] if the goal is
    Unsupported (dropped — no ι fallback). *)
val emit_goal_decl : string -> Syntax_pp.prd -> string option
