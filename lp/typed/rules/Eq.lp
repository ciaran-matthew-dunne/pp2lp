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
