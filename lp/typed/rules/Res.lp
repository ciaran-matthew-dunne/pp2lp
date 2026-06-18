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

// ⋀(∎ ∷ X ∷ Y) = (X ∧ Y) — the 2-element snoc conjunction is binary ∧ (EQC2_1).
// (⋀₂_* come from lemmas/ConjList, re-exported by the Prelude.)
opaque symbol conj2_eq [X Y : Prop] : π ((⋀ (∎ ∷ X ∷ Y)) = (X ∧ Y)) ≔
begin
  assume X Y;
  refine propExt _ _
    (λ h, ∧ᵢ (⋀₂_hd h) (⋀₂_snd h))
    (λ h, ⋀₂_intro (∧ₑ₁ h) (∧ₑ₂ h))
end;

// ============================================================
// Per-connective equality lemmas (§A.1–A.5, A.13)
// ============================================================

// AND1: (¬⋀(ps∷P)⇒R) = ((¬P⇒R) ∧ (¬⋀ps⇒R))   [last-first]
opaque symbol and1_eq [ps : 𝕃* o] [P R : Prop]
  : π ((¬ ⋀ (ps ∷ P) ⇒ R) = ((¬ P ⇒ R) ∧ (¬ ⋀ ps ⇒ R))) ≔
begin
  assume ps P R;
  refine propExt _ _ _ _
    { assume h; refine ∧ᵢ
        (λ hnp, h (λ hand, hnp (⋀_last hand)))
        (λ hni, h (λ hand, hni (⋀_init hand))) }
    { assume h hnand;
      have hnand2 : π (¬ (⋀ ps ∧ P))
        { assume hand; refine hnand (⋀_intro (∧ₑ₁ hand) (∧ₑ₂ hand)) };
      have hor : π (¬ ⋀ ps ∨ ¬ P)
        { refine =⇒ (deMorgan_∧ (⋀ ps) P) hnand2 };
      refine ∨ₑ hor _ _
        { assume hni; refine ∧ₑ₂ h hni }
        { assume hnp; refine ∧ₑ₁ h hnp } }
end;

// AND2: ¬⋀(ps∷P) = (⋀ps ⇒ ¬P)
opaque symbol and2_eq [ps : 𝕃* o] [P : Prop]
  : π (¬ ⋀ (ps ∷ P) = (⋀ ps ⇒ ¬ P)) ≔
begin
  assume ps P;
  refine propExt _ _ _ _
    { assume h hps hp; refine h (⋀_intro hps hp) }
    { assume h hand; refine h (⋀_init hand) (⋀_last hand) }
end;

// AND3: (⋀(ps∷P)⇒R) = (⋀ps ⇒ (P⇒R))
opaque symbol and3_eq [ps : 𝕃* o] [P R : Prop]
  : π ((⋀ (ps ∷ P) ⇒ R) = (⋀ ps ⇒ (P ⇒ R))) ≔
begin
  assume ps P R;
  refine propExt _ _ _ _
    { assume h hps hp; refine h (⋀_intro hps hp) }
    { assume h hand; refine h (⋀_init hand) (⋀_last hand) }
end;

// AND4: ⋀(ps∷P) = (P ∧ ⋀ps)   [last-first reordering for AND4_1]
opaque symbol and4_eq [ps : 𝕃* o] [P : Prop]
  : π (⋀ (ps ∷ P) = (P ∧ ⋀ ps)) ≔
begin
  assume ps P;
  refine propExt _ _ _ _
    { assume h; refine ∧ᵢ (⋀_last h) (⋀_init h) }
    { assume h; refine ⋀_intro (∧ₑ₂ h) (∧ₑ₁ h) }
end;

// OR1: ¬(P∨Q)⇒R = (¬P⇒¬Q⇒R)
opaque symbol or1_eq [P Q R : Prop]
  : π ((¬ (P ∨ Q) ⇒ R) = (¬ P ⇒ (¬ Q ⇒ R))) ≔
begin
  assume P Q R;
  refine propExt _ _ _ _
    { assume h1 hnp hnq;
      have hnpq : π (¬ (P ∨ Q))
        { assume hpq; refine ∨ₑ hpq _ _
          { assume hp; refine hnp hp }
          { assume hq; refine hnq hq } };
      refine h1 hnpq }
    { assume h1 hnpq;
      have hnpnq : π (¬ P ∧ ¬ Q) { refine =⇒ (deMorgan_∨ P Q) hnpq };
      refine h1 (∧ₑ₁ hnpnq) (∧ₑ₂ hnpnq) }
end;

// OR2: ¬(P∨Q) = (¬Q ∧ ¬P)
opaque symbol or2_eq [P Q : Prop]
  : π (¬ (P ∨ Q) = (¬ Q ∧ ¬ P)) ≔
begin assume P Q; rewrite deMorgan_∨; rewrite ∧_com; reflexivity end;

// OR3: (P∨Q)⇒R = (Q⇒R) ∧ (P⇒R)
opaque symbol or3_eq [P Q R : Prop]
  : π (((P ∨ Q) ⇒ R) = ((Q ⇒ R) ∧ (P ⇒ R))) ≔
begin
  assume P Q R;
  refine propExt _ _ _ _
    { assume h; refine ∧ᵢ (λ hq, h (∨ᵢ₂ hq)) (λ hp, h (∨ᵢ₁ hp)) }
    { assume h hpq; refine ∨ₑ hpq _ _
      { assume hp; refine ∧ₑ₂ h hp }
      { assume hq; refine ∧ₑ₁ h hq } }
end;

// OR4: P∨Q = (¬P⇒Q). P, Q explicit to avoid HO-unification issues.
opaque symbol or4_eq (P Q : Prop)
  : π ((P ∨ Q) = (¬ P ⇒ Q)) ≔
begin
  assume P Q;
  refine propExt _ _ _ _
    { assume hpq hnp; refine ∨ₑ hpq _ _
      { assume hp; refine ⊥ₑ (hnp hp) }
      { assume hq; refine hq } }
    { assume h1; refine ∨ₑ (em P) _ _
      { assume hp; refine ∨ᵢ₁ hp }
      { assume hnp; refine ∨ᵢ₂ (h1 hnp) } }
end;

// IMP1: ¬(P⇒Q)⇒R = (P⇒¬Q⇒R)
opaque symbol imp1_eq [P Q R : Prop]
  : π ((¬ (P ⇒ Q) ⇒ R) = (P ⇒ (¬ Q ⇒ R))) ≔
begin
  assume P Q R;
  rewrite ¬⇒=∧¬;
  refine propExt _ _ _ _
    { assume h1 hp hnq; refine h1 (∧ᵢ hp hnq) }
    { assume h1 h2; refine h1 (∧ₑ₁ h2) (∧ₑ₂ h2) }
end;

// IMP2: ¬(P⇒Q) = (¬Q ∧ P)
opaque symbol imp2_eq [P Q : Prop]
  : π (¬ (P ⇒ Q) = (¬ Q ∧ P)) ≔
begin assume P Q; rewrite ¬⇒=∧¬; rewrite ∧_com; reflexivity end;

// IMP3: (P⇒Q)⇒R = (Q⇒R) ∧ (¬P⇒R)
opaque symbol imp3_eq [P Q R : Prop]
  : π (((P ⇒ Q) ⇒ R) = ((Q ⇒ R) ∧ (¬ P ⇒ R))) ≔
begin
  assume P Q R;
  refine propExt _ _ _ _
    { assume h; refine ∧ᵢ
      (λ hq, h (λ h0, hq))
      (λ hnp, h (λ hp, ⊥ₑ (hnp hp))) }
    { assume h hpq; refine ∨ₑ (em P) _ _
      { assume hp; refine ∧ₑ₁ h (hpq hp) }
      { assume hnp; refine ∧ₑ₂ h hnp } }
end;

// EQV1: ¬(P⇔Q)⇒R = (P⇒¬Q⇒R) ∧ (¬P⇒Q⇒R)
opaque symbol eqv1_eq [P Q R : Prop]
  : π ((¬ (P ⇔ Q) ⇒ R) = ((P ⇒ (¬ Q ⇒ R)) ∧ (¬ P ⇒ (Q ⇒ R)))) ≔
begin
  assume P Q R;
  refine propExt _ _ _ _
    { assume h; refine ∧ᵢ
      (λ hp hnq, h (λ heqv, hnq (∧ₑ₁ heqv hp)))
      (λ hnp hq, h (λ heqv, hnp (∧ₑ₂ heqv hq))) }
    { assume h hneqv;
      refine ∨ₑ (em P) _ _
      { assume hp; refine ∨ₑ (em Q) _ _
        { assume hq;
          have heqv : π (P ⇔ Q) { refine ∧ᵢ (λ h0, hq) (λ h0, hp) };
          refine ⊥ₑ (hneqv heqv) }
        { assume hnq; refine ∧ₑ₁ h hp hnq } }
      { assume hnp; refine ∨ₑ (em Q) _ _
        { assume hq; refine ∧ₑ₂ h hnp hq }
        { assume hnq;
          have heqv : π (P ⇔ Q)
            { refine ∧ᵢ (λ hp, ⊥ₑ (hnp hp)) (λ hq, ⊥ₑ (hnq hq)) };
          refine ⊥ₑ (hneqv heqv) } } }
end;

// EQV2: ¬(P⇔Q) = (P⇒¬Q) ∧ (¬Q⇒P)
opaque symbol eqv2_eq [P Q : Prop]
  : π (¬ (P ⇔ Q) = ((P ⇒ ¬ Q) ∧ (¬ Q ⇒ P))) ≔
begin
  assume P Q;
  refine propExt _ _ _ _
    { assume hneqv;
      refine ∧ᵢ
        (λ hp hq, hneqv (∧ᵢ (λ h0, hq) (λ h0, hp)))
        (λ hnq, ¬¬ₑ P (λ hnp,
          hneqv (∧ᵢ (λ hp, ⊥ₑ (hnp hp)) (λ hq, ⊥ₑ (hnq hq))))) }
    { assume hand heqv;
      refine ∨ₑ (em Q) _ _
        { assume hq; refine ∧ₑ₁ hand (∧ₑ₂ heqv hq) hq }
        { assume hnq;
          have hp : π P { refine ∧ₑ₂ hand hnq };
          have hq : π Q { refine ∧ₑ₁ heqv hp };
          refine hnq hq } }
end;

// EQV3: (P⇔Q)⇒R = (P⇒Q⇒R) ∧ (¬P⇒¬Q⇒R)
opaque symbol eqv3_eq [P Q R : Prop]
  : π (((P ⇔ Q) ⇒ R) = ((P ⇒ (Q ⇒ R)) ∧ (¬ P ⇒ (¬ Q ⇒ R)))) ≔
begin
  assume P Q R;
  refine propExt _ _ _ _
    { assume h; refine ∧ᵢ
      (λ hp hq, h (∧ᵢ (λ h0, hq) (λ h0, hp)))
      (λ hnp hnq, h (∧ᵢ
        (λ hp, ⊥ₑ (hnp hp))
        (λ hq, ⊥ₑ (hnq hq)))) }
    { assume h heqv;
      refine ∨ₑ (em P) _ _
      { assume hp;
        have hq : π Q { refine ∧ₑ₁ heqv hp };
        refine ∧ₑ₁ h hp hq }
      { assume hnp;
        refine ∨ₑ (em Q) _ _
        { assume hq;
          have hp : π P { refine ∧ₑ₂ heqv hq };
          refine ⊥ₑ (hnp hp) }
        { assume hnq; refine ∧ₑ₂ h hnp hnq } } }
end;

// EQV4: (P⇔Q) = (P⇒Q) ∧ (Q⇒P). Definitional in stdlib (⇔ ≔ λp q, …).
opaque symbol eqv4_eq [P Q : Prop]
  : π ((P ⇔ Q) = ((P ⇒ Q) ∧ (Q ⇒ P))) ≔
begin assume P Q; reflexivity end;

// NOT1: ¬¬P⇒R = (P⇒R)
opaque symbol not1_eq [P R : Prop]
  : π ((¬ ¬ P ⇒ R) = (P ⇒ R)) ≔
begin
  assume P R;
  refine propExt _ _ _ _
    { assume h1 hp; refine h1 (λ hnp, hnp hp) }
    { assume h1 hnnp; refine h1 (¬¬ₑ P hnnp) }
end;

// ============================================================
// Deferred bridges, now typed (were τ ι in old rules/Res.lp)
// ============================================================

// EVR3: (E=E)⇒P = P  (polymorphic over the element code a).
opaque symbol evr3_eq [a] [E : τ a] [P : Prop]
  : π (((E = E) ⇒ P) = P) ≔
begin
  assume a E P;
  refine propExt _ _ _ _
    { assume h1; refine h1 (eq_refl E) }
    { assume h1 h2; refine h1 }
end;

// OPR1 bridge: (x=E ⇒ P x) = (x=E ⇒ P E).
opaque symbol opr1_eq [a] [E : τ a] (P : τ a → Prop) (x : τ a)
  : π ((x = E ⇒ P x) = (x = E ⇒ P E)) ≔
begin
  assume a E P x;
  refine propExt _ _ _ _
    { assume hyp hxe; have px : π (P x) { refine hyp hxe };
      rewrite left hxe; refine px }
    { assume hyp hxe; have pe : π (P E) { refine hyp hxe };
      rewrite hxe; refine pe }
end;

// OPR2 bridge: (E=x ⇒ P x) = (E=x ⇒ P E).
opaque symbol opr2_eq [a] [E : τ a] (P : τ a → Prop) (x : τ a)
  : π ((E = x ⇒ P x) = (E = x ⇒ P E)) ≔
begin
  assume a E P x;
  refine propExt _ _ _ _
    { assume hyp hex; have px : π (P x) { refine hyp hex };
      rewrite hex; refine px }
    { assume hyp hex; have pe : π (P E) { refine hyp hex };
      rewrite left hex; refine pe }
end;

// (a↦b)=(c↦d) = (a=c ∧ b=d) — typed pair injectivity (EQC1/2_1).  Typed
// pair_inj/pair_cong take args component-grouped, so the calls reorder to a c b d.
opaque symbol pair_eq_decomp [α β] [a : τ α] [b : τ β] [c : τ α] [d : τ β]
  : π (((a ↦ b) = (c ↦ d)) = ((a = c) ∧ (b = d))) ≔
begin
  assume α β a b c d;
  refine propExt _ _
    (λ h, pair_inj a c b d h)
    (λ h, pair_cong a c b d (∧ₑ₁ h) (∧ₑ₂ h))
end;

// ---- XST bridges (quantifier De Morgan; HT) — used by Xst.lp's _1 forms ----

// XST7: ((∃-block, P) ⇒ R) = (∀-block, P ⇒ R)
opaque symbol xst7_eq [s] [P : HT s → Prop] [R : Prop]
  : π (((`??h v, P v) ⇒ R) = (`!!h v, P v ⇒ R)) ≔
begin
  assume s P R;
  refine propExt _ _ _ _
    { assume hir; refine pi_to_!!h _
        (λ v hPv, hir (pi_to_??h_intro P v hPv)) }
    { assume hall hex; refine pi_to_??h_elim P
        (λ v hpv, !!h_to_pi (λ v, P v ⇒ R) hall v hpv) hex }
end;

// XST6: ¬(∃-block, P) = (∀-block, ¬P)  (quantifier De Morgan).
opaque symbol xst6_eq [s] [P : HT s → Prop]
  : π ((¬ (`??h v, P v)) = (`!!h v, ¬ (P v))) ≔
begin
  assume s P;
  refine propExt _ _ _ _
    { assume hne; refine pi_to_!!h (λ v, ¬ (P v))
        (λ v hpv, hne (pi_to_??h_intro P v hpv)) }
    { assume hall hex; refine pi_to_??h_elim P
        (λ v hpv, !!h_to_pi (λ v, ¬ (P v)) hall v hpv) hex }
end;

// XST61: ¬(∃v·¬P v) = (∀v·P v) — De Morgan then double negation.
opaque symbol xst61_eq [s] [P : HT s → Prop]
  : π ((¬ (`??h v, ¬ (P v))) = (`!!h v, P v)) ≔
begin
  assume s P;
  refine eq_trans xst6_eq (!!h_cong (λ v, not_not_eq))
end;

// XST8: (∃-block, P) = ((∀-block, ¬P) ⇒ ⊥)
opaque symbol xst8_eq [s] [P : HT s → Prop]
  : π ((`??h v, P v) = ((`!!h v, ¬ (P v)) ⇒ ⊥)) ≔
begin
  assume s P;
  refine propExt _ _ _ _
    { assume hex hall; refine pi_to_??h_elim P
        (λ v hpv, !!h_to_pi (λ v, ¬ (P v)) hall v hpv) hex }
    { assume hc; refine ¬¬ₑ _ (λ hne,
        hc (pi_to_!!h (λ v, ¬ (P v))
              (λ v hpv, hne (pi_to_??h_intro P v hpv)))) }
end;
