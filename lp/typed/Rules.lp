// Rules.lp — the typed encoding's full import surface for EMITTED PROOFS
//   (MIGRATION.md Phase 3): the foundation Prelude + every typed rule family.
//   Emitted typed proofs `require open pp2lp.typed.Rules` to cite ALL1/AND4/AR8/…
//
// No cycle: the rule files open `pp2lp.typed.Prelude` (the foundation); this
// aggregator opens the Prelude + the rule files; nothing opens this aggregator.
// (Analogue of the old `pp2lp.Prelude`, which re-exported B + lemmas + rules.)
require open
  pp2lp.typed.Prelude
  pp2lp.typed.rules.Res
  pp2lp.typed.rules.Neg
  pp2lp.typed.rules.Disj
  pp2lp.typed.rules.Impl
  pp2lp.typed.rules.Equiv
  pp2lp.typed.rules.TrueFalse
  pp2lp.typed.rules.Conj
  pp2lp.typed.rules.Axm
  pp2lp.typed.rules.Eq
  pp2lp.typed.rules.All
  pp2lp.typed.rules.Xst
  pp2lp.typed.rules.Nrm
  pp2lp.typed.rules.Arith
  pp2lp.typed.rules.Bool;
