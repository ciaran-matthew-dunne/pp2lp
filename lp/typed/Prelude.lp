// Prelude.lp — the typed encoding's single import surface (MIGRATION.md 1.6).
//
// Aggregates the typed foundation (1.1–1.6b) so a downstream file (rule ports,
// emitted .lp) imports the whole typed tower — codes, membership, HT, native
// ℤ/𝔹, and the Prop-level ⋀/Res — with one `require open pp2lp.typed.Prelude`.
//
// `Res` is the self-contained `pp2lp.typed.Res` (1.6b), NOT B.lp's: a qualified
// `require pp2lp.B` would not re-export `B.*` to consumers, and opening B clashes
// on the τ ι `prod`/`↦`/`ϵ`/`eapp`.  So ⋀/Res are re-exported UNQUALIFIED here.
require open
  pp2lp.typed.Codes
  pp2lp.typed.Mem
  pp2lp.typed.HT
  pp2lp.typed.IntZ
  pp2lp.typed.BoolB
  pp2lp.typed.Res
  pp2lp.typed.lemmas.ConjList;

// The rule library reasons classically (as B.lp does): expose Classic/PropExt
// (`¬¬ₑ`, `em`, `propExt`, `=⇒`) at the import surface.
require open Stdlib.Classic Stdlib.PropExt;
