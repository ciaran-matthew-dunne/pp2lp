// rules/Res.lp — generic equality combinators shared by the per-rule `_1`
//   (Result-form) variants (MIGRATION.md 2.0).
//
// Ported from lp/rules/Res.lp's "Generic equality combinators" section.  These
// are propositional facts about the connective transformations of §A — pure
// Prop / ⋀ level, so they carry over verbatim on the typed Prelude.  Deferred to
// their families: conj2_eq (needs ConjList ⋀₂ lemmas — Phase 2.1 Conj),
// pair_eq_decomp (typed pairs — Phase 2.2 Eq), leq_zero_eq (ℤ — Phase 2.5 Arith).
// The per-connective `_eq` lemmas (and*/or*/imp*/eqv*/not1) come next (2.0b).
require open pp2lp.typed.Prelude;

opaque symbol eq_trans [a] [P Q R : τ a]
  : π (P = Q) → π (Q = R) → π (P = R) ≔
begin assume a P Q R h1 h2; rewrite h1; refine h2 end;

// A true proposition equals ⊤ (Schema-0 result bridge, §8.13).
opaque symbol prop_eq_top [P : Prop] (hp : π P) : π (P = ⊤) ≔
begin
  assume P hp;
  refine propExt _ _ _ _
  { assume h; refine ⊤ᵢ }
  { assume h; refine hp }
end;

// ¬⊤ = ⊥ (for VR2_1's passthrough).
opaque symbol not_top_eq_bot : π ((¬ ⊤) = ⊥) ≔
begin
  refine propExt _ _ _ _
    { assume h; refine h ⊤ᵢ }
    { assume h; refine ⊥ₑ h }
end;

// Equality is commutative as a propositional equality (BOOL21/22_1).
opaque symbol eq_comm_prop [a] (x y : τ a) : π ((x = y) = (y = x)) ≔
begin assume a x y; refine propExt _ _ (λ h, eq_sym h) (λ h, eq_sym h) end;

// ¬¬A = A (classical) — XST51/61_1 double-negation passthroughs.
opaque symbol not_not_eq [A : Prop] : π ((¬ ¬ A) = A) ≔
begin assume A; refine propExt _ _ (λ h, ¬¬ₑ A h) (λ h hn, hn h) end;

// (¬⊥ ⇒ R) = R — ¬⊥ is provable, antecedent drops (FX1_1).
opaque symbol not_bot_imp_eq [R : Prop] : π ((¬ ⊥ ⇒ R) = R) ≔
begin assume R; refine propExt _ _ (λ h, h (λ b, b)) (λ hr _, hr) end;

// Conj congruence: lift independent equalities to their conjunction.
opaque symbol conj_eq [A B S1 S2 : Prop]
  : π (A = S1) → π (B = S2) → π ((A ∧ B) = (S1 ∧ S2)) ≔
begin assume A B S1 S2 h1 h2; rewrite h1; rewrite h2; reflexivity end;

// Conj associativity (right ↔ left), for ALL7/XST8 continuations.
opaque symbol ∧_assoc [A B C : Prop]
  : π ((A ∧ (B ∧ C)) = ((A ∧ B) ∧ C)) ≔
begin
  assume A B C;
  refine propExt _ _ _ _
  { assume h; refine ∧ᵢ (∧ᵢ (∧ₑ₁ h) (∧ₑ₁ (∧ₑ₂ h))) (∧ₑ₂ (∧ₑ₂ h)) }
  { assume h; refine ∧ᵢ (∧ₑ₁ (∧ₑ₁ h)) (∧ᵢ (∧ₑ₂ (∧ₑ₁ h)) (∧ₑ₂ h)) }
end;

// Antecedent equivalence → implication equality (AND5_1).
opaque symbol ante_cong [C C' R : Prop]
  : (π C → π C') → (π C' → π C) → π ((C ⇒ R) = (C' ⇒ R)) ≔
begin
  assume C C' R fwd bwd;
  refine propExt _ _ _ _
    { assume h hc'; refine h (bwd hc') }
    { assume h hc; refine h (fwd hc) }
end;

// Implication right congruence.
opaque symbol imp_cong_r [P Q R : Prop]
  : π (Q = R) → π ((P ⇒ Q) = (P ⇒ R)) ≔
begin assume P Q R h; rewrite h; reflexivity end;

// Implication right congruence under the antecedent (mechanism behind IMP4_1U).
opaque symbol imp_cong_r_under [P Q R : Prop]
  (h : π P → π (Q = R)) : π ((P ⇒ Q) = (P ⇒ R)) ≔
begin
  assume P Q R h;
  refine propExt _ _ _ _
  { assume f hp; refine =⇒ (h hp) (f hp) }
  { assume f hp; refine =⇒ (eq_sym (h hp)) (f hp) }
end;

// Implication left congruence.
opaque symbol imp_cong_l [P P' Q : Prop]
  : π (P = P') → π ((P ⇒ Q) = (P' ⇒ Q)) ≔
begin assume P P' Q h; rewrite h; reflexivity end;

// Negation congruence.
opaque symbol not_cong [A B : Prop]
  : π (A = B) → π ((¬ A) = (¬ B)) ≔
begin assume A B h; rewrite h; reflexivity end;

// Snoc-list last-element congruence: rewrite the final conjunct of a `⋀`.
opaque symbol conj_snoc_last_cong [ps : 𝕃* o] [P Q : Prop]
  : π (P = Q) → π (⋀ (ps ∷ P) = ⋀ (ps ∷ Q)) ≔
begin assume ps P Q h; rewrite h; reflexivity end;

// Swap the last two conjuncts.
opaque symbol conj_swap_last2 [ps : 𝕃* o] [P Q : Prop]
  : π (⋀ (ps ∷ P ∷ Q) = ⋀ (ps ∷ Q ∷ P)) ≔
begin
  assume ps P Q;
  refine propExt _ _ _ _
  { assume h;
    refine ⋀_intro (⋀_intro (⋀_init (⋀_init h)) (⋀_last h))
                   (⋀_last (⋀_init h)) }
  { assume h;
    refine ⋀_intro (⋀_intro (⋀_init (⋀_init h)) (⋀_last h))
                   (⋀_last (⋀_init h)) }
end;

// Init congruence: rewrite everything below the last conjunct.
opaque symbol conj_init_cong [ps qs : 𝕃* o] [P : Prop]
  : π (⋀ ps = ⋀ qs) → π (⋀ (ps ∷ P) = ⋀ (qs ∷ P)) ≔
begin
  assume ps qs P h;
  refine propExt _ _ _ _
  { assume hc; refine ⋀_intro (=⇒ h (⋀_init hc)) (⋀_last hc) }
  { assume hc; refine ⋀_intro (=⇒ (eq_sym h) (⋀_init hc)) (⋀_last hc) }
end;

// Strip a known antecedent: π P → ((P ⇒ Q) = Q).
opaque symbol imp_known_drop [P Q : Prop]
  : π P → π ((P ⇒ Q) = Q) ≔
begin
  assume P Q hp;
  refine propExt _ _ _ _
  { assume hpq; refine hpq hp }
  { assume hq hp2; refine hq }
end;
