// Existential quantifier rules (§A.8) — typed encoding (MIGRATION.md 2.3).
//
// Tuple n → HT s; ??→??h, !!→!!h; pi_to_??_intro→pi_to_??h_intro, pi_to_??_elim→
// pi_to_??h_elim, pi_to_!!→pi_to_!!h, !!_to_pi→!!h_to_pi, !!_cong→!!h_cong.  The
// xst6/7/8/61_eq bridges are the typed ones (rules/Res.lp).
//
// DEFERRED (as ALL1/2/4): the split-one-binder existential merge rules XST1/2/3/4
// + compound_to_nested_∃/nested_to_compound_∃ (old `Tuple (+1 n)`).  In HT a
// special case of the curried merge; emitter pre-merges (flatten_binds).
require open pp2lp.typed.rules.Res;

// ---- Negative side: ¬∃ … / ¬(∃ …) ⇒ R ----

// XST5: (∀-block, ¬P) ⇒ R → ¬(∃-block, P) ⇒ R
opaque symbol XST5 [s] [P : HT s → Prop] [R : Prop]
  : π ((`!!h v, ¬ (P v)) ⇒ R)
  → π (¬ (`??h v, P v) ⇒ R) ≔
begin
  assume s P R h1 h2;
  refine h1 (pi_to_!!h (λ v, ¬ (P v))
    (λ v hpv, h2 (pi_to_??h_intro P v hpv)))
end;

// XST51: (∀-block, P) ⇒ R → ¬(∃-block, ¬P) ⇒ R
opaque symbol XST51 [s] [P : HT s → Prop] [R : Prop]
  : π ((`!!h v, P v) ⇒ R)
  → π (¬ (`??h v, ¬ (P v)) ⇒ R) ≔
begin
  assume s P R h1 h2;
  refine h1 (pi_to_!!h P (λ v,
    ¬¬ₑ (P v) (λ hnpv, h2 (pi_to_??h_intro (λ v, ¬ (P v)) v hnpv))))
end;

// XST6: ∀-block, ¬P → ¬(∃-block, P)
opaque symbol XST6 [s] [P : HT s → Prop]
  : π (`!!h v, ¬ (P v))
  → π (¬ (`??h v, P v)) ≔
begin
  assume s P h1 h2;
  refine pi_to_??h_elim P
    (λ v hpv, !!h_to_pi (λ v, ¬ (P v)) h1 v hpv) h2
end;

// XST61: ∀-block, P → ¬(∃-block, ¬P)
opaque symbol XST61 [s] [P : HT s → Prop]
  : π (`!!h v, P v)
  → π (¬ (`??h v, ¬ (P v))) ≔
begin
  assume s P h1 h2;
  refine pi_to_??h_elim (λ v, ¬ (P v))
    (λ v hnpv, hnpv (!!h_to_pi P h1 v)) h2
end;

// ---- Positive side: ∃ … ⇒ R / ∃ … ----

// XST7: ∀-block, P ⇒ R → (∃-block, P) ⇒ R
opaque symbol XST7 [s] [P : HT s → Prop] [R : Prop]
  : π (`!!h v, P v ⇒ R)
  → π ((`??h v, P v) ⇒ R) ≔
begin
  assume s P R h1 h2;
  refine pi_to_??h_elim P
    (λ v hPv, !!h_to_pi (λ v, P v ⇒ R) h1 v hPv) h2
end;

// XST8: result-based ∃-introduction (per-tuple Res chain ρ normalising ¬P).
opaque symbol XST8 [s] [P : HT s → Prop]
  (ρ : Π v : HT s, Res (¬ (P v)))
  : π ((`!!h v, res_tm (ρ v)) ⇒ ⊥) → π (`??h v, P v) ≔
begin
  assume s P ρ h_after;
  refine ¬¬ₑ (`??h v, P v) _;
  assume hne;
  refine h_after (pi_to_!!h (λ v, res_tm (ρ v)) (λ v,
    =⇒ (res_eq (ρ v))
       (λ hpv, hne (pi_to_??h_intro P v hpv))))
end;

// ---- `_1` (Result-form) variants — §8.13 ----
// (The merge `_1` forms XST1_1–XST4_1 are not ported — see the DEFERRED note.)

symbol XST5_1 [s] [P : HT s → Prop] [R : Prop]
  (r : Res ((`!!h v, ¬ (P v)) ⇒ R))
  : Res (¬ (`??h v, P v) ⇒ R)
  ≔ mk_1 (res_tm r) (eq_trans (imp_cong_l xst6_eq) (res_eq r));

symbol XST51_1 [s] [P : HT s → Prop] [R : Prop]
  (r : Res ((`!!h v, P v) ⇒ R))
  : Res (¬ (`??h v, ¬ (P v)) ⇒ R)
  ≔ mk_1 (res_tm r) (eq_trans (imp_cong_l xst61_eq) (res_eq r));

symbol XST6_1 [s] [P : HT s → Prop]
  (r : Res (`!!h v, ¬ (P v)))
  : Res (¬ (`??h v, P v))
  ≔ mk_1 (res_tm r) (eq_trans xst6_eq (res_eq r));

symbol XST61_1 [s] [P : HT s → Prop]
  (r : Res (`!!h v, P v))
  : Res (¬ (`??h v, ¬ (P v)))
  ≔ mk_1 (res_tm r) (eq_trans xst61_eq (res_eq r));

// XST7_1: (∃-block, P) ⇒ R via (∀-block, P ⇒ R).
symbol XST7_1 [s] [P : HT s → Prop] [R : Prop]
  (r : Res (`!!h v, P v ⇒ R)) : Res ((`??h v, P v) ⇒ R)
  ≔ mk_1 (res_tm r) (eq_trans xst7_eq (res_eq r));

// XST8_1 (XST8'): result-form ∃-introduction (cf. ALL7_1).
symbol XST8_1 [s] [P : HT s → Prop]
  (ρ : Π v : HT s, Res (¬ (P v)))
  (r : Res ((`!!h v, res_tm (ρ v)) ⇒ ⊥)) : Res (`??h v, P v) ≔
begin
  assume s P ρ r;
  refine mk_1 (res_tm r) _;
  have h1 : π ((`??h v, P v) = ((`!!h v, res_tm (ρ v)) ⇒ ⊥))
    { refine eq_trans (@xst8_eq s P) (imp_cong_l (!!h_cong (λ v, res_eq (ρ v)))) };
  refine eq_trans h1 (res_eq r)
end;
