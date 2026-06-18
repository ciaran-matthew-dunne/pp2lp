// Arithmetic rules (§A.14) — typed encoding, native ℤ (MIGRATION.md 2.5).
//
// The old Arith.lp is over `τ ι` with the named operators leq/minus/plus/neg/
// 𝟏/𝟎 and `ϵ INT` premises.  On native ℤ (τ int ↪ ℤ) these become Stdlib.Z's
// ≤ / + / — / 1 / 0 and the `ϵ INT` premises VANISH (the type IS the typing).
// The arith lemmas (Z_neg_add, Z_leq_of_sub, ≤_antisym, …) are IntZ.lp's.
//
// This slice: AR8/AR9/AR12 — the antisymmetry closer and the two leq-implication
// rules, ported from the validated native_int.lp seed (renamed to plain names).
// TODO 2.5: AR1–7, AR10, AR11, AR13 + the `_1` result-forms.
require open pp2lp.typed.rules.Res;

// AR9: E = F; (F ≤ 0) ⇒ R  ⊢  (E ≤ 0) ⇒ R
opaque symbol AR9 [E : ℤ] (F : ℤ) [R : Prop]
  : π (E = F) → π ((F ≤ 0) ⇒ R) → π ((E ≤ 0) ⇒ R) ≔
begin assume E F R heq hf h; refine hf _; rewrite left heq; refine h end;

// AR12: (a ≤ b → P) ⊢ (a ≤ b) ⇒ P
opaque symbol AR12 [a b : ℤ] [P : Prop]
  : (π (a ≤ b) → π P) → π ((a ≤ b) ⇒ P) ≔
begin assume a b P h1 h2; refine h1 h2 end;

// AR8: the antisymmetry closer.  Old signature carried three `ϵ INT` premises
// (a/b/c in INT); on native ℤ they are gone and the body uses Stdlib.Z directly.
//   (a + —b) ≤ 0 ;  a + c = 0 ;  (b = a) ⇒ ((c + b ≤ 0) ⇒ R)  ⊢  (c + b ≤ 0) ⇒ R
opaque symbol AR8 (a : ℤ) [b c : ℤ] [R : Prop]
  : π ((a + — b) ≤ 0)
  → π (a + c = 0)
  → π ((b = a) ⇒ (((c + b) ≤ 0) ⇒ R))
  → π (((c + b) ≤ 0) ⇒ R) ≔
begin
  assume a b c R hab hac hR hcb;
  have hc : π (c = — a) {
    rewrite left (z0l c);
    rewrite left (Z_neg_add a);
    rewrite +_assoc (— a) a c;
    rewrite hac;
    refine z0r (— a)
  };
  have hba : π (b ≤ a) {
    refine Z_leq_of_sub b a _;
    rewrite left hc;
    rewrite +_com b c;
    refine hcb
  };
  refine hR (eq_sym (≤_antisym a b (Z_leq_of_sub a b hab) hba)) hcb
end;

// ---- Simple AR rules (need only Stdlib.Z ≤_refl / Prop) ----

// AR1: H ⊢ R → H ⊢ (E ≤ E) ⇒ R
opaque symbol AR1 [E : ℤ] [R : Prop]
  : π R → π ((E ≤ E) ⇒ R) ≔
begin assume E R h h0; refine h end;

// AR10: solver(P) = Q; H ⊢ Q ⇒ R → H ⊢ P ⇒ R  (pure Prop)
opaque symbol AR10 [P Q R : Prop]
  : π (P = Q) → π (Q ⇒ R) → π (P ⇒ R) ≔
begin assume P Q R heq h1 h2; refine h1 (=⇒ heq h2) end;

// AR11: H ⊢ ¬(E ≤ E) ⇒ P
opaque symbol AR11 [E : ℤ] [P : Prop]
  : π (¬ (E ≤ E) ⇒ P) ≔
begin assume E P h; refine ⊥ₑ (h (≤_refl E)) end;

// (E ≤ E) ⇒ R ≡ R — the antecedent is always true (≤_refl).  Mirrors evr3_eq.
opaque symbol ar1_eq [E : ℤ] [R : Prop] : π (((E ≤ E) ⇒ R) = R) ≔
begin
  assume E R;
  refine propExt _ _ _ _
    { assume h; refine h (≤_refl E) }
    { assume h h0; refine h }
end;

// ---- `_1` (Result-form) variants ----

symbol AR1_1 [E : ℤ] [R : Prop]
  (r : Res R) : Res ((E ≤ E) ⇒ R)
  ≔ mk_1 (res_tm r) (eq_trans (@ar1_eq E R) (res_eq r));
