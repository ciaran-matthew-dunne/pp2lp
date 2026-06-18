// Equality rules (§A.13) — typed encoding (MIGRATION.md 2.2).
//
// Exp ≃ Exp is Leibniz equality, polymorphic over Set codes: the old `[E : τ ι]`
// becomes `[a] [E : τ a]` (Stdlib's `=`/`eq_refl`/`eq_sym`/`=_idem` are already
// code-polymorphic, so the bodies are unchanged).  EAXM91/92 use the HT recipe
// (Tuple n→HT s, !!→!!h, !!_to_pi→!!h_to_pi).
//
// This slice: the scalar/HT equality BASE rules.  Deferred to later 2.2 slices:
// OPR (substitution), EQC (typed pair decomposition), EQS (typed set_ext), ECTR
// (substitution contexts), and every `_1` result-form variant.
require open pp2lp.typed.rules.Res;

// ---- EVR (equality reflexivity) ----

// EVR1: H ⊢ ¬(E = E) ⇒ P
opaque symbol EVR1 [a] [E : τ a] [P]
  : π (¬ (E = E) ⇒ P) ≔
begin assume a E P h; refine ⊥ₑ (h (eq_refl E)) end;

// EVR11: n ≠ m → H ⊢ (n = m) ⇒ P.  (Old form carried unused `ϵ NAT` premises —
// NAT is a τ ι set with no typed counterpart and the proof never used them, so
// they are dropped.)
opaque symbol EVR11 [a] [n m : τ a] [P]
  : π (n ≠ m) → π ((n = m) ⇒ P) ≔
begin assume a n m P h1 h2; refine ⊥ₑ (h1 h2) end;

// EVR2: H ⊢ ⊥ → H ⊢ ¬(E = E)
opaque symbol EVR2 [a] [E : τ a]
  : π ⊥ → π (¬ (E = E)) ≔
begin assume a E h h0; refine h end;

// EVR3: H ⊢ P → H ⊢ (E = E) ⇒ P
opaque symbol EVR3 [a] [E : τ a] [P]
  : π P → π ((E = E) ⇒ P) ≔
begin assume a E P h h0; refine h end;

// EVR4: H ⊢ E = E
opaque symbol EVR4 [a] [E : τ a]
  : π (E = E) ≔
begin assume a E; reflexivity end;

// ---- EAXM (equality axioms due to commutativity) ----

// EAXM1: ¬(F = E) in H → H ⊢ (E = F) ⇒ P
opaque symbol EAXM1 [a] [E F : τ a] [P]
  : π (¬ (F = E)) → π ((E = F) ⇒ P) ≔
begin assume a E F P h1 h2; refine ⊥ₑ (h1 (eq_sym h2)) end;

// EAXM2: (F = E) in H → H ⊢ ¬(E = F) ⇒ P
opaque symbol EAXM2 [a] [E F : τ a] [P]
  : π (F = E) → π (¬ (E = F) ⇒ P) ≔
begin assume a E F P h1 h2; refine ⊥ₑ (h2 (eq_sym h1)) end;

// EAXM31: (F = E) in H → H ⊢ E = F
opaque symbol EAXM31 [a] [E F : τ a]
  : π (F = E) → π (E = F) ≔
begin assume a E F h; refine eq_sym h end;

// EAXM32: ¬(F = E) in H → H ⊢ ¬(E = F)
opaque symbol EAXM32 [a] [E F : τ a]
  : π (¬ (F = E)) → π (¬ (E = F)) ≔
begin assume a E F h1 h2; refine h1 (eq_sym h2) end;

// EIMP51: ¬(F = E) in H; H ⊢ P → H ⊢ ¬(E = F) ⇒ P
opaque symbol EIMP51 [a] [E F : τ a] [P]
  : π (¬ (F = E)) → π P → π (¬ (E = F) ⇒ P) ≔
begin assume a E F P h1 h2 h3; refine h2 end;

// EIMP52: (F = E) in H; H ⊢ P → H ⊢ (E = F) ⇒ P
opaque symbol EIMP52 [a] [E F : τ a] [P]
  : π (F = E) → π P → π ((E = F) ⇒ P) ≔
begin assume a E F P h1 h2 h3; refine h2 end;

// ---- EAXM91/EAXM92: AXM9 extensions for equality commutativity (HT) ----

// EAXM91: !!-block ¬(⊤ ∧ p=q) in H; v instantiation tuple → H ⊢ (q v = p v) ⇒ Q
opaque symbol EAXM91 [s] [a] [p q : HT s → τ a] (v : HT s) [Q]
  : π (`!!h u, ¬ (⊤ ∧ (p u = q u)))
  → π ((q v = p v) ⇒ Q) ≔
begin
  assume s a p q v Q hall h;
  refine ⊥ₑ (!!h_to_pi (λ u, ¬ (⊤ ∧ (p u = q u))) hall v
              (∧ᵢ ⊤ᵢ (eq_sym h)))
end;

// EAXM92: !!-block ¬(⊤ ∧ ¬(p=q)) in H; v instantiation tuple → H ⊢ ¬(q v = p v) ⇒ Q
opaque symbol EAXM92 [s] [a] [p q : HT s → τ a] (v : HT s) [Q]
  : π (`!!h u, ¬ (⊤ ∧ ¬ (p u = q u)))
  → π (¬ (q v = p v) ⇒ Q) ≔
begin
  assume s a p q v Q hall h;
  refine ⊥ₑ (h (eq_sym _));
  refine ¬¬ₑ (p v = q v) _;
  assume hnpq;
  refine !!h_to_pi (λ u, ¬ (⊤ ∧ ¬ (p u = q u))) hall v
         (∧ᵢ ⊤ᵢ hnpq)
end;

// ---- OPR (one-point rules / substitution from equality) ----
// Polymorphic over the element code a; bodies use rewrite (code-agnostic).

opaque symbol OPR1 [a] [E x : τ a] (P : τ a → Prop)
  : π (P E) → π ((x = E) ⇒ P x) ≔
begin assume a E x P hpe heq; rewrite heq; refine hpe end;

opaque symbol OPR2 [a] [E x : τ a] (P : τ a → Prop)
  : π (P E) → π ((E = x) ⇒ P x) ≔
begin assume a E x P hpe heq; rewrite left heq; refine hpe end;

// ---- ECTR (contradiction due to equalities; substitution) ----
// Q/P : τ a → Prop is the predicate with the substituted point abstracted out.

// ECTR1: ¬Q E, Q F in H → H ⊢ (E=F) ⇒ P
opaque symbol ECTR1 [a] [E F : τ a] (Q : τ a → Prop) [P]
  : π (¬ (Q E)) → π (Q F) → π ((E = F) ⇒ P) ≔
begin
  assume a E F Q P hnq hr heq;
  have hqe : π (Q E) { rewrite heq; refine hr };
  refine ⊥ₑ (hnq hqe)
end;

// ECTR2: ¬Q E, Q F in H → H ⊢ (F=E) ⇒ P
opaque symbol ECTR2 [a] [E F : τ a] (Q : τ a → Prop) [P]
  : π (¬ (Q E)) → π (Q F) → π ((F = E) ⇒ P) ≔
begin
  assume a E F Q P hnq hr heq;
  have hqe : π (Q E) { rewrite left heq; refine hr };
  refine ⊥ₑ (hnq hqe)
end;

// ECTR3: (E=F), P F in H → H ⊢ ¬P ⇒ Q
opaque symbol ECTR3 [a] [E F : τ a] (P : τ a → Prop) [Q]
  : π (E = F) → π (P F) → π (¬ (P E) ⇒ Q) ≔
begin
  assume a E F P Q heq hr hnp;
  have hpe : π (P E) { rewrite heq; refine hr };
  refine ⊥ₑ (hnp hpe)
end;

// ECTR4: (F=E), P F in H → H ⊢ ¬P ⇒ Q
opaque symbol ECTR4 [a] [E F : τ a] (P : τ a → Prop) [Q]
  : π (F = E) → π (P F) → π (¬ (P E) ⇒ Q) ≔
begin
  assume a E F P Q heq hr hnp;
  have hpe : π (P E) { rewrite left heq; refine hr };
  refine ⊥ₑ (hnp hpe)
end;

// ECTR5: (E=F), ¬P F in H → H ⊢ P ⇒ Q
opaque symbol ECTR5 [a] [E F : τ a] (P : τ a → Prop) [Q]
  : π (E = F) → π (¬ (P F)) → π ((P E) ⇒ Q) ≔
begin
  assume a E F P Q heq hnr hp;
  have hpf : π (P F) { rewrite (eq_sym heq); refine hp };
  refine ⊥ₑ (hnr hpf)
end;

// ECTR6: (F=E), ¬P F in H → H ⊢ P ⇒ Q
opaque symbol ECTR6 [a] [E F : τ a] (P : τ a → Prop) [Q]
  : π (F = E) → π (¬ (P F)) → π ((P E) ⇒ Q) ≔
begin
  assume a E F P Q heq hnr hp;
  have hpf : π (P F) { rewrite heq; refine hp };
  refine ⊥ₑ (hnr hpf)
end;

// ---- EQC (typed pair equality decomposition) ----
// Typed pairs: (a ↦ b) : τ (prod α β) with a,c : τ α and b,d : τ β.  The typed
// pair_cong/pair_inj (Mem.lp) take args component-grouped (p q r s), so the calls
// are `pair_cong a c b d` / `pair_inj a c b d` (vs the old pair-grouped a b c d).

// EQC1: H ⊢ (¬(a=c) ∨ ¬(b=d)) ⇒ P → H ⊢ ¬((a↦b)=(c↦d)) ⇒ P
opaque symbol EQC1 [α β] [a : τ α] [b : τ β] [c : τ α] [d : τ β] [P]
  : π ((¬ (a = c) ∨ ¬ (b = d)) ⇒ P)
  → π (¬ ((a ↦ b) = (c ↦ d)) ⇒ P) ≔
begin
  assume α β a b c d P h1 h2;
  refine h1 _;
  refine ∨ₑ (em (a = c)) _ _
  { assume hac; refine ∨ₑ (em (b = d)) _ _
    { assume hbd; refine ⊥ₑ (h2 (pair_cong a c b d hac hbd)) }
    { assume hnbd; refine ∨ᵢ₂ hnbd } }
  { assume hnac; refine ∨ᵢ₁ hnac }
end;

// EQC2: H ⊢ (a=c) ∧ (b=d) ⇒ P → H ⊢ ((a↦b)=(c↦d)) ⇒ P
opaque symbol EQC2 [α β] [a : τ α] [b : τ β] [c : τ α] [d : τ β] [P]
  : π (⋀ (∎ ∷ (a = c) ∷ (b = d)) ⇒ P)
  → π (((a ↦ b) = (c ↦ d)) ⇒ P) ≔
begin
  assume α β a b c d P h1 h2;
  refine h1 (⋀₂_intro (∧ₑ₁ (pair_inj a c b d h2)) (∧ₑ₂ (pair_inj a c b d h2)))
end;

// ---- EQS (set equality) ----
// eql_set(E,F) ≔ ∀x.(x∈E ⇔ x∈F), bridged to E = F by the typed set_ext.

symbol eql_set [c] (X Y : τ (pow c)) ≔
  (`∀ x : τ c, (x ϵ X) ⇔ (x ϵ Y));

// eql_set E F = (E = F), as a propositional equality (typed set extensionality).
opaque symbol eql_set_eq [c] [E F : τ (pow c)] : π (eql_set E F = (E = F)) ≔
begin
  assume c E F;
  refine propExt _ _ (λ h, ∧ₑ₂ (set_ext E F) h) (λ h, ∧ₑ₁ (set_ext E F) h)
end;

// EQS1: H ⊢ (E=F) ⇒ R → H ⊢ eql_set(E,F) ⇒ R
opaque symbol EQS1 [c] [E F : τ (pow c)] [R]
  : π ((E = F) ⇒ R) → π (eql_set E F ⇒ R) ≔
begin
  assume c E F R h1 h2;
  refine h1 (∧ₑ₂ (set_ext E F) h2)
end;

// EQS2: H ⊢ ⊥ ⇒ R → H ⊢ ¬eql_set(E,F) ⇒ R (PP skips the marker's proof; the
// emitter supplies the stored eql_set evidence as the explicit first argument).
opaque symbol EQS2 [c] [E F : τ (pow c)] [R]
  : π (eql_set E F) → π (⊥ ⇒ R) → π (¬ eql_set E F ⇒ R) ≔
begin
  assume c E F R hev hbot hneg;
  refine hbot (hneg hev)
end;

// EQS2 store evidence rebuilt from the two refuted-inclusion universals PP's
// normalisation leaves in H.  Tuple 1 → HT (◇ ⊙ c), prj 0 → hprj _0 (Nat zero,
// NOT bare 0 which is ℤ), unit ⨾ x → hcons hunit x, !! → !!h.
opaque symbol eql_set_intro [c] [E F : τ (pow c)]
  (h1 : π (`!!h v : HT (◇ ⊙ c), ¬ (⋀ ((∎ ∷ (hprj _0 v ϵ E)) ∷ (¬ (hprj _0 v ϵ F))))))
  (h2 : π (`!!h v : HT (◇ ⊙ c), ¬ (⋀ ((∎ ∷ (hprj _0 v ϵ F)) ∷ (¬ (hprj _0 v ϵ E))))))
  : π (eql_set E F) ≔
begin
  assume c E F h1 h2 x;
  refine ∧ᵢ _ _
  { assume hx;
    refine ¬¬ₑ (x ϵ F) _;
    assume hnf;
    refine !!h_to_pi _ h1 (hcons hunit x) (⋀₂_intro hx hnf) }
  { assume hf;
    refine ¬¬ₑ (x ϵ E) _;
    assume hne;
    refine !!h_to_pi _ h2 (hcons hunit x) (⋀₂_intro hf hne) }
end;

// ---- `_1` (Result-form) variants — §8.13 ----
// Codes thread through exactly as in the base rules; =_idem/¬=_idem take the
// code explicitly (a, was ι).

symbol EVR1_1 [a] [E : τ a] [P : Prop] : Res (¬ (E = E) ⇒ P)
  ≔ mk_0 (prop_eq_top EVR1);

symbol EVR2_1 [a] [E : τ a]
  (r : Res ⊥) : Res (¬ (E = E))
  ≔ mk_1 (res_tm r) (eq_trans (¬=_idem a E) (res_eq r));

symbol EVR3_1 [a] [E : τ a] [P : Prop]
  (r : Res P) : Res ((E = E) ⇒ P)
  ≔ mk_1 (res_tm r) (eq_trans evr3_eq (res_eq r));

symbol EVR4_1 [a] [E : τ a] : Res (E = E) ≔ mk_0 (=_idem a E);

symbol EVR11_1 [a] [n m : τ a] [P : Prop] (h : π (¬ (n = m)))
  : Res ((n = m) ⇒ P) ≔ mk_0 (prop_eq_top (λ heq, ⊥ₑ (h heq)));

symbol EAXM1_1 [a] [E F : τ a] [P : Prop] (h : π (¬ (F = E)))
  : Res ((E = F) ⇒ P) ≔ mk_0 (prop_eq_top (EAXM1 h));
symbol EAXM2_1 [a] [E F : τ a] [P : Prop] (h : π (F = E))
  : Res (¬ (E = F) ⇒ P) ≔ mk_0 (prop_eq_top (EAXM2 h));

symbol EAXM31_1 [a] [E F : τ a]
  (r : Res (F = E)) : Res (E = F)
  ≔ mk_1 (res_tm r) (eq_trans (eq_comm_prop E F) (res_eq r));

symbol EAXM32_1 [a] [E F : τ a]
  (r : Res (¬ (F = E))) : Res (¬ (E = F))
  ≔ mk_1 (res_tm r) (eq_trans (not_cong (eq_comm_prop E F)) (res_eq r));

symbol EIMP51_1 [a] [E F : τ a] [P : Prop] (h : π (¬ (E = F)))
  (r : Res P) : Res (¬ (E = F) ⇒ P)
  ≔ mk_1 (res_tm r) (eq_trans (imp_known_drop h) (res_eq r));

symbol EIMP52_1 [a] [E F : τ a] [P : Prop] (h : π (E = F))
  (r : Res P) : Res ((E = F) ⇒ P)
  ≔ mk_1 (res_tm r) (eq_trans (imp_known_drop h) (res_eq r));

symbol EAXM91_1 [s] [a] [p q : HT s → τ a] (v : HT s) [Q : Prop]
  (h : π (q v = p v)) (r : Res Q) : Res ((q v = p v) ⇒ Q)
  ≔ mk_1 (res_tm r) (eq_trans (imp_known_drop h) (res_eq r));

symbol EAXM92_1 [s] [a] [p q : HT s → τ a] (v : HT s) [Q : Prop]
  (h : π (¬ (q v = p v))) (r : Res Q) : Res (¬ (q v = p v) ⇒ Q)
  ≔ mk_1 (res_tm r) (eq_trans (imp_known_drop h) (res_eq r));

symbol OPR1_1 [a] [E : τ a] (P : τ a → Prop) [x : τ a]
  (r : Res (x = E ⇒ P E)) : Res (x = E ⇒ P x)
  ≔ mk_1 (res_tm r) (eq_trans (opr1_eq P x) (res_eq r));

symbol OPR2_1 [a] [E : τ a] (P : τ a → Prop) [x : τ a]
  (r : Res (E = x ⇒ P E)) : Res (E = x ⇒ P x)
  ≔ mk_1 (res_tm r) (eq_trans (opr2_eq P x) (res_eq r));

symbol EQC1_1 [α β] [a : τ α] [b : τ β] [c : τ α] [d : τ β] [P : Prop]
  (r : Res ((¬ (a = c) ∨ ¬ (b = d)) ⇒ P))
  : Res (¬ ((a ↦ b) = (c ↦ d)) ⇒ P)
  ≔ mk_1 (res_tm r)
       (eq_trans (imp_cong_l (eq_trans (not_cong pair_eq_decomp)
                                       (deMorgan_∧ (a = c) (b = d))))
                 (res_eq r));

symbol EQC2_1 [α β] [a : τ α] [b : τ β] [c : τ α] [d : τ β] [P : Prop]
  (r : Res (⋀ (∎ ∷ (a = c) ∷ (b = d)) ⇒ P))
  : Res (((a ↦ b) = (c ↦ d)) ⇒ P)
  ≔ mk_1 (res_tm r)
       (eq_trans (imp_cong_l (eq_trans pair_eq_decomp (eq_sym conj2_eq)))
                 (res_eq r));

symbol EQS1_1 [c] [E F : τ (pow c)] [R : Prop]
  (r : Res ((E = F) ⇒ R)) : Res (eql_set E F ⇒ R)
  ≔ mk_1 (res_tm r) (eq_trans (imp_cong_l eql_set_eq) (res_eq r));

symbol EQS2_1 [c] [E F : τ (pow c)] [R : Prop]
  (r : Res (¬ (E = F) ⇒ R)) : Res (¬ eql_set E F ⇒ R)
  ≔ mk_1 (res_tm r) (eq_trans (imp_cong_l (not_cong eql_set_eq)) (res_eq r));

symbol ECTR1_1 [a] [E F : τ a] (Q : τ a → Prop) [P : Prop]
  (h1 : π (¬ (Q E))) (h2 : π (Q F)) : Res ((E = F) ⇒ P)
  ≔ mk_0 (prop_eq_top (ECTR1 Q h1 h2));

symbol ECTR2_1 [a] [E F : τ a] (Q : τ a → Prop) [P : Prop]
  (h1 : π (¬ (Q E))) (h2 : π (Q F)) : Res ((F = E) ⇒ P)
  ≔ mk_0 (prop_eq_top (ECTR2 Q h1 h2));

symbol ECTR3_1 [a] [E F : τ a] (P : τ a → Prop) [Q : Prop]
  (h1 : π (E = F)) (h2 : π (P F)) : Res (¬ (P E) ⇒ Q)
  ≔ mk_0 (prop_eq_top (ECTR3 P h1 h2));

symbol ECTR4_1 [a] [E F : τ a] (P : τ a → Prop) [Q : Prop]
  (h1 : π (F = E)) (h2 : π (P F)) : Res (¬ (P E) ⇒ Q)
  ≔ mk_0 (prop_eq_top (ECTR4 P h1 h2));

symbol ECTR5_1 [a] [E F : τ a] (P : τ a → Prop) [Q : Prop]
  (h1 : π (E = F)) (h2 : π (¬ (P F))) : Res ((P E) ⇒ Q)
  ≔ mk_0 (prop_eq_top (ECTR5 P h1 h2));

symbol ECTR6_1 [a] [E F : τ a] (P : τ a → Prop) [Q : Prop]
  (h1 : π (F = E)) (h2 : π (¬ (P F))) : Res ((P E) ⇒ Q)
  ≔ mk_0 (prop_eq_top (ECTR6 P h1 h2));
