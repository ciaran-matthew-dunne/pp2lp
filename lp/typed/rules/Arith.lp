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

// ---- AR2-7, AR13: the leq/antisymmetry/discreteness rules (native ℤ) ----
// `≪`≔`≤`; `>`≔`¬≤`; `minus a b`≔`a + — b`; the `ϵ INT` premises are gone.

// AR2: a > b ⊢ (a ≤ b) ⇒ R   (a,b concrete literals; > is ¬≤, so absurd).
opaque symbol AR2 (a b : ℤ) [R : Prop]
  : π (a > b) → π ((a ≤ b) ⇒ R) ≔
begin assume a b R hgt h; refine ⊥ₑ (hgt h) end;

// AR3: ((1 + —a) ≤ 0) ⇒ R ⊢ ¬(a ≤ 0) ⇒ R   (discreteness: ¬(a≤0) ⇒ 1≤a).
opaque symbol AR3 (a : ℤ) [R : Prop]
  : π (((1 + — a) ≤ 0) ⇒ R)
  → π (¬ (a ≤ 0) ⇒ R) ≔
begin
  assume a R h hna;
  refine h (Z_sub_leq 1 a (Z_discrete a hna))
end;

// AR4: F ≤ 0 ; (E + F) > 0 ⊢ (E ≤ 0) ⇒ R   (sum of non-positives is non-positive).
opaque symbol AR4 [E : ℤ] [R : Prop] [F : ℤ]
  : π (F ≤ 0)
  → π ((E + F) > 0)
  → π ((E ≤ 0) ⇒ R) ≔
begin
  assume E R F hF hEF hE;
  refine ⊥ₑ (hEF (Z_add_leq_zero E F hE hF))
end;

// AR5: a ≤ 0 ; (—a ≤ 0) ⇒ ((a = 0) ⇒ R) ⊢ (—a ≤ 0) ⇒ R   (antisymmetry).
opaque symbol AR5 [a : ℤ] [R : Prop]
  : π (a ≤ 0)
  → π ((— a ≤ 0) ⇒ ((a = 0) ⇒ R))
  → π ((— a ≤ 0) ⇒ R) ≔
begin
  assume a R ha hR hna;
  refine hR hna (leq_antisym_Z a 0 ha (Z_neg_leq a hna))
end;

// AR6: dual to AR5.
opaque symbol AR6 [a : ℤ] [R : Prop]
  : π (— a ≤ 0)
  → π ((a ≤ 0) ⇒ ((a = 0) ⇒ R))
  → π ((a ≤ 0) ⇒ R) ≔
begin
  assume a R hna hR ha;
  refine hR ha (leq_antisym_Z a 0 ha (Z_neg_leq a hna))
end;

// AR7: (c + b) ≤ 0 ; a + c = 0 ; (b = a) ⇒ (((a+—b) ≤ 0) ⇒ R) ⊢ ((a+—b) ≤ 0) ⇒ R.
// Dual of AR8 (hypothesis/antecedent swapped); same antisymmetry argument.
opaque symbol AR7 [a b : ℤ] (c : ℤ) [R : Prop]
  : π ((c + b) ≤ 0)
  → π (a + c = 0)
  → π ((b = a) ⇒ (((a + — b) ≤ 0) ⇒ R))
  → π (((a + — b) ≤ 0) ⇒ R) ≔
begin
  assume a b c R hcb hac hR hab;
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
  refine hR (eq_sym (≤_antisym a b (Z_leq_of_sub a b hab) hba)) hab
end;

// AR13: (1 + —a) = b ; b ≤ 0 ⊢ ¬(a ≤ 0)   (1 ≤ a from b ≤ 0, then 1 ≤ 0, absurd).
opaque symbol AR13 [a b : ℤ]
  : π ((1 + — a) = b)
  → π (b ≤ 0)
  → π (¬ (a ≤ 0)) ≔
begin
  assume a b heq hb ha;
  have h1 : π ((1 + — a) ≤ 0) { rewrite heq; refine hb };
  refine Z_one_not_leq_zero (≤_trans 1 a 0 (Z_leq_of_sub 1 a h1) ha)
end;

// ---- AR3 forward-normalisation helpers + leq_zero_eq (native ℤ) ----

// (E ≤ 0) congruence along E = F (AR9_1).
opaque symbol leq_zero_eq [E F : ℤ] : π (E = F) → π ((E ≤ 0) = (F ≤ 0)) ≔
begin assume E F h; rewrite h; reflexivity end;

// (1 + —a) ≤ 0  ⊢  ¬(a ≤ 0)   (transports an INS witness back).
opaque symbol not_leq_of_sub1 (a : ℤ) : π ((1 + — a) ≤ 0) → π (¬ (a ≤ 0)) ≔
begin
  assume a h ha;
  refine Z_one_not_leq_zero (≤_trans 1 a 0 (Z_leq_of_sub 1 a h) ha)
end;

// ¬(a ≤ 0) = ((1 + —a) ≤ 0) along (1 + —a) = r (the AR3_F propositional bridge).
opaque symbol ar3f_eq (a r : ℤ) : π ((1 + — a) = r) → π ((¬ (a ≤ 0)) = (r ≤ 0)) ≔
begin
  assume a r eq;
  rewrite left eq;
  refine propExt _ _ _ _
  { assume hna; refine Z_sub_leq 1 a (Z_discrete a hna) }
  { assume hsub; refine not_leq_of_sub1 a hsub }
end;

// (a ≤ b) = ((a + —b) ≤ 0).
opaque symbol sub_leq_eq (a b : ℤ) : π ((a ≤ b) = ((a + — b) ≤ 0)) ≔
begin assume a b; refine propExt _ _ (Z_sub_leq a b) (Z_leq_of_sub a b) end;

// (1 + —(—x)) = (1 + x)  (bridge for AR3 over a negated argument).
opaque symbol ar3_bridge_neg (x : ℤ) : π ((1 + — (— x)) = (1 + x)) ≔
begin assume x; rewrite —_idem x; reflexivity end;

// AR3': bridged AR3 for a neg-normalised sub-premise term r.
opaque symbol AR3' (a r : ℤ) [R : Prop]
  : π ((1 + — a) = r)
  → π ((r ≤ 0) ⇒ R)
  → π (¬ (a ≤ 0) ⇒ R) ≔
begin
  assume a r R eq h;
  refine AR3 a _;
  assume h0;
  refine h _;
  rewrite left eq;
  refine h0
end;

// ---- `_1` (Result-form) variants ----

symbol AR3_1 (a : ℤ) [R : Prop]
  (r : Res (((1 + — a) ≤ 0) ⇒ R)) : Res (¬ (a ≤ 0) ⇒ R)
  ≔ mk_1 (res_tm r)
       (eq_trans (imp_cong_l (ar3f_eq a (1 + — a) (eq_refl (1 + — a)))) (res_eq r));

symbol AR3'_1 (a r : ℤ) [R : Prop]
  (eq : π ((1 + — a) = r))
  (cont : Res ((r ≤ 0) ⇒ R)) : Res (¬ (a ≤ 0) ⇒ R)
  ≔ mk_1 (res_tm cont)
       (eq_trans (imp_cong_l (ar3f_eq a r eq)) (res_eq cont));

symbol AR4_1 [E : ℤ] [R : Prop] (F : ℤ)
  (hf : π (F ≤ 0)) (hef : π ((E + F) > 0)) : Res ((E ≤ 0) ⇒ R)
  ≔ mk_0 (prop_eq_top (@AR4 E R F hf hef));

symbol AR5_1 [a : ℤ] [R : Prop] (h0 : π (a = 0))
  (r : Res ((— a ≤ 0) ⇒ ((a = 0) ⇒ R))) : Res ((— a ≤ 0) ⇒ R)
  ≔ mk_1 (res_tm r)
       (eq_trans (eq_sym (imp_cong_r (imp_known_drop h0))) (res_eq r));

symbol AR6_1 [a : ℤ] [R : Prop] (h0 : π (a = 0))
  (r : Res ((a ≤ 0) ⇒ ((a = 0) ⇒ R))) : Res ((a ≤ 0) ⇒ R)
  ≔ mk_1 (res_tm r)
       (eq_trans (eq_sym (imp_cong_r (imp_known_drop h0))) (res_eq r));

symbol AR7_1 [a b : ℤ] (c : ℤ) [R : Prop] (hab : π (a = b))
  (r : Res ((a = b) ⇒ (((a + — b) ≤ 0) ⇒ R)))
  : Res (((a + — b) ≤ 0) ⇒ R)
  ≔ mk_1 (res_tm r) (eq_trans (eq_sym (imp_known_drop hab)) (res_eq r));

symbol AR8_1 (a : ℤ) [b c : ℤ] [R : Prop] (hab : π (a = b))
  (r : Res ((a = b) ⇒ (((c + b) ≤ 0) ⇒ R)))
  : Res (((c + b) ≤ 0) ⇒ R)
  ≔ mk_1 (res_tm r) (eq_trans (eq_sym (imp_known_drop hab)) (res_eq r));

symbol AR9_1 [E : ℤ] (F : ℤ) [R : Prop]
  (he : π (E = F))
  (r : Res ((F ≤ 0) ⇒ R)) : Res ((E ≤ 0) ⇒ R)
  ≔ mk_1 (res_tm r) (eq_trans (imp_cong_l (leq_zero_eq he)) (res_eq r));

symbol AR10_1 [P Q R : Prop]
  (heq : π (P = Q)) (r : Res (Q ⇒ R)) : Res (P ⇒ R)
  ≔ mk_1 (res_tm r) (eq_trans (imp_cong_l heq) (res_eq r));

symbol AR11_1 [E : ℤ] [P : Prop] : Res (¬ (E ≤ E) ⇒ P)
  ≔ mk_0 (prop_eq_top (@AR11 E P));

symbol AR12_1 [a b : ℤ] [P : Prop] (h : π (a ≤ b))
  (r : Res P) : Res ((a ≤ b) ⇒ P)
  ≔ mk_1 (res_tm r) (eq_trans (imp_known_drop h) (res_eq r));

symbol AR13_1 [a b : ℤ] (h : π (¬ (a ≤ 0))) : Res (¬ (a ≤ 0))
  ≔ mk_0 (prop_eq_top h);
