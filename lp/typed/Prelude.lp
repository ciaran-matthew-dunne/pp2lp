// Prelude.lp — the typed encoding's single import surface (MIGRATION.md 1.6a).
//
// Aggregates the typed foundation (1.1–1.5) so a downstream file (rule ports,
// emitted .lp) imports the whole typed tower with one `require open
// pp2lp.typed.Prelude`.
//
// The Prop-level ⋀/Res machinery is added in 1.6b: it must be re-exported
// UNQUALIFIED (so rule ports and emitted goals see `Res`/`⋀`/`mk_res`/… without
// a `B.` prefix and with their rewrite rules live).  A qualified `require pp2lp.B`
// does NOT achieve this — Lambdapi does not re-export a non-opened require to
// consumers (verified: a module opening this Prelude could not see `B.*`), and
// opening B clashes on the τ ι `prod`/`↦`/`ϵ`/`eapp`.  So 1.6b copies the
// element-agnostic 𝕃*/⋀/Res section into a self-contained `pp2lp.typed.Res`
// (built on Stdlib + Impred's `o`), which this Prelude will then re-export.
require open
  pp2lp.typed.Codes
  pp2lp.typed.Mem
  pp2lp.typed.HT
  pp2lp.typed.IntZ
  pp2lp.typed.BoolB;
