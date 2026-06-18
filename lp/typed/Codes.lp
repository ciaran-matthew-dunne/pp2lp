// Codes.lp — the Set codes of the fully typed B encoding (MIGRATION.md 1.1).
//
// Every B type is a Lambdapi `Set` code; every B object lives in `τ <code>`.
// There is NO universal domain: Stdlib.Set's `ι` exists but the typed tower
// never uses it (a goal the reconstruction can't type is Unsupported, dropped).
//
// Imported codes:  int  (Stdlib.Z,    τ int ↪ ℤ)   — ℤ
//                  bool (Stdlib.Bool, τ bool ↪ …)  — BOOL
//                  Set, τ, el         (Stdlib.Set)
// New codes here:  pow a   = ℙ(a)   (a set, decoded as a predicate)
//                  prod a b = a × b (typed ordered pairs, built with ↦)
//
// This file builds on Stdlib only — NOT on B.lp, whose `prod`/`↦` are the old
// uni-typed `τ ι → τ ι → τ ι` operators.  The Prop-level machinery (⋀/Res) is
// reused later (1.6) where the towers are reconciled.
require open Stdlib.Set Stdlib.Prop Stdlib.Bool Stdlib.Z;

// ---- ℙ(a): a set of a's IS a predicate on its elements --------------------
// (so membership x ϵ S, defined in 1.2, is just application S x).
constant symbol pow : Set → Set;
rule τ (pow $a) ↪ (τ $a → Prop);

// ---- a × b: typed ordered pairs --------------------------------------------
// `prod a b` is the code; `↦` is the (only) pair constructor, carrying the
// slot codes implicitly.  Projections, injectivity and congruence are proved
// over this constructor in 1.2 (Mem.lp).
constant symbol prod : Set → Set → Set;
constant symbol ↦ [a b] : τ a → τ b → τ (prod a b);
notation ↦ infix right 6;
