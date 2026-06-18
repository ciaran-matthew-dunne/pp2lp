// Res.lp — Prop-level n-ary conjunction (⋀) and result lists (Res) for the typed
//   encoding (MIGRATION.md 1.6b).
//
// Copied from B.lp's ⋀/Res section: this machinery is ELEMENT-AGNOSTIC — it lives
// over `o` (Stdlib.Impred, τ o ↪ Prop) and the polymorphic snoc list 𝕃*, and uses
// NONE of the τ ι set-theory symbols.  So it is self-contained on Stdlib, and the
// Prelude can re-export ⋀/Res UNQUALIFIED (a qualified `require pp2lp.B` does not
// re-export to consumers; see 1.6a).  Phase 5 deletes B.lp's copy, keeping this.
//
// The derived surgery lemmas (⋀_push_front, conj_concat_eq, ⋀₂_*, …) live in
// lemmas/ConjList.lp for the old tower; their typed copies are ported with the
// Conj rules (Phase 2.1).
require open Stdlib.Set Stdlib.Prop Stdlib.Bool Stdlib.Eq Stdlib.Impred;

// snoc list: grows on the right (∷), empty is ∎.
(a : Set) inductive 𝕃* : TYPE ≔
  | ∎ : 𝕃* a
  | ∷ : 𝕃* a → τ a → 𝕃* a;
notation ∷ infix left 5;

symbol list* : Set → Set;
rule τ (list* $a) ↪ 𝕃* $a;

symbol ite [a] : 𝔹 → τ a → τ a → τ a;
rule ite true $x _  ↪ $x
with ite false _ $y ↪ $y;

symbol is_nil [a] : 𝕃* a → 𝔹;
rule is_nil ∎       ↪ true
with is_nil (_ ∷ _) ↪ false;

// ⊤ elements are discharged conjuncts (PP drops them); result lists must too.
// Sequential: the ⊤-rules must precede the general cons rule.
sequential symbol concat [a] : 𝕃* a → 𝕃* a → 𝕃* a;
rule concat $xs ∎ ↪ $xs
with concat ∎ $ys ↪ $ys
with concat ($xs ∷ ⊤) $ys ↪ concat $xs $ys
with concat $xs ($ys ∷ ⊤) ↪ concat $xs $ys
with concat $xs ($ys ∷ $y) ↪ (concat $xs $ys) ∷ $y;

symbol dropl [a] : 𝕃* a → 𝕃* a;
rule dropl ∎          ↪ ∎
with dropl ($xs ∷ $x) ↪ ite (is_nil $xs) ∎ ((dropl $xs) ∷ $x);

symbol popl [a] : 𝕃* a → τ a;
rule popl ($xs ∷ $x) ↪ ite (is_nil $xs) $x (popl $xs);

symbol pushl [a] : τ a → 𝕃* a → 𝕃* a;
rule pushl $x ∎ ↪ (∎ ∷ $x)
with pushl $x ($ys ∷ $y) ↪ (pushl $x $ys) ∷ $y;

injective symbol ⋀ : 𝕃* o → Prop;
notation ⋀ prefix 30;
rule ⋀ (∎ ∷ $p) ↪ $p
with ⋀ ($ps ∷ ⊤) ↪ ⋀ $ps;

sequential symbol ⋀_snoc : Prop → Prop → Prop;
rule ⋀_snoc (⋀ $ps) $p ↪ ⋀ ($ps ∷ $p)
with ⋀_snoc $p $q ↪ ⋀ (∎ ∷ $p ∷ $q);

symbol conj : 𝕃* o → τ o;
rule conj ∎ ↪ ⊤
with conj ($p ∷ $q) ↪ ite (is_nil $p) ($q) (⋀ ($p ∷ $q));

injective symbol Res : τ o → TYPE;
symbol mk_res [t] (ts : 𝕃* o) : π (t = conj ts) → Res t;
symbol res_ts [t] (r : Res t) : 𝕃* o;
symbol res_eq [t] (r : Res t) : π (t = conj (res_ts r));
rule res_ts (mk_res $ts _)  ↪ $ts;
rule res_eq (mk_res _ $prf) ↪ $prf;

// Defined (not a rule) so `res_tm r ≡ conj (res_ts r)` holds for a variable r too.
symbol res_tm [t] (r : Res t) : τ o ≔ conj (res_ts r);

// Singleton result: `conj (∎ ∷ x) ≡ x`, so a leaf/passthrough proof `π (t = x)` fits.
symbol mk_1 [t] (x : τ o) (prf : π (t = x)) : Res t ≔ mk_res (∎ ∷ x) prf;

// Discharged result (t = ⊤): the empty list, which concat erases anywhere.
symbol mk_0 [t] (prf : π (t = ⊤)) : Res t ≔ mk_res ∎ prf;

// Structural intro/eliminators (the trusted axiomatisation of ⋀).
symbol ⋀_nil_prf : π (⋀ ∎);
symbol ⋀_intro [ps : 𝕃* o] [P : Prop] : π (⋀ ps) → π P → π (⋀ (ps ∷ P));
symbol ⋀_init  [ps : 𝕃* o] [P : Prop] : π (⋀ (ps ∷ P)) → π (⋀ ps);
symbol ⋀_last  [ps : 𝕃* o] [P : Prop] : π (⋀ (ps ∷ P)) → π P;
