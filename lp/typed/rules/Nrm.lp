// Normalisation rules (§A.9) — typed encoding (MIGRATION.md 2.4).
//
// Tuple n → HT s; ♢→♢h, !!→!!h, ??→??h; the *_to_pi / pi_to_* / ⋀ machinery as
// in All/Xst.  NRM8/9 are the seed HTuple.lp ports (htake/hdrop).  NRM1 uses the
// HT inhabitant `hinh` (added to HT.lp).
//
// This slice: NRM1–9 (logical transformations under ♢ + compound↔mixed splits).
// Later slices: NRM10–30 (incl. the eapp/membership/pinning set-fragment rules),
// the `_1` result-forms, and the typed nrm*_eq bridges.
require open pp2lp.typed.rules.Res;

// ---- NRM1-7: Logical transformations under `♢` ----

// NRM1: x not free in P; H ⊢ P ⇒ S → H ⊢ (♢x · P) ⇒ S
opaque symbol NRM1 [s] [P S : Prop]
  : π (P ⇒ S)
  → π ((`♢h _ : HT s, P) ⇒ S) ≔
begin
  assume s P S h1 h2;
  refine h1 (♢h_to_pi (λ _ : HT s, P) h2 (@hinh s))
end;

// NRM2: x not free in P; H ⊢ (P ⇒ ♢x · Q) ⇒ S → H ⊢ ♢x · (P ⇒ Q) ⇒ S
opaque symbol NRM2 [s] [P : Prop] [Q : HT s → Prop] [S : Prop]
  : π ((P ⇒ (`♢h v, Q v)) ⇒ S)
  → π ((`♢h v, P ⇒ Q v) ⇒ S) ≔
begin
  assume s P Q S h1 h2;
  refine h1 (λ p,
    pi_to_♢h Q (λ v, ♢h_to_pi (λ v', P ⇒ Q v') h2 v p))
end;

// NRM3: x not free in Q; H ⊢ (Q ⇒ S) ∧ ((∀x · ¬P) ⇒ S) → H ⊢ ♢x · (P ⇒ Q) ⇒ S
opaque symbol NRM3 [s] [P : HT s → Prop] [Q S : Prop]
  : π (⋀_snoc (Q ⇒ S) ((`!!h v, ¬ (P v)) ⇒ S))
  → π ((`♢h v, P v ⇒ Q) ⇒ S) ≔
begin
  assume s P Q S h1 h2;
  refine ∨ₑ (em (`??h v, P v)) _ _
  { assume hex;
    refine pi_to_??h_elim P
      (λ v hpv, (⋀₂_hd h1) (♢h_to_pi (λ v', P v' ⇒ Q) h2 v hpv)) hex }
  { assume hnex;
    refine (⋀₂_snd h1) (pi_to_!!h (λ v, ¬ (P v))
      (λ v hpv, hnex (pi_to_??h_intro P v hpv))) }
end;

// NRM4: x not free in Q; H ⊢ (Q ⇒ ♢x · (P ⇒ R)) ⇒ S → H ⊢ ♢x · (P ⇒ Q ⇒ R) ⇒ S
opaque symbol NRM4 [s] [P R : HT s → Prop] [Q S : Prop]
  : π ((Q ⇒ (`♢h v, P v ⇒ R v)) ⇒ S)
  → π ((`♢h v, P v ⇒ Q ⇒ R v) ⇒ S) ≔
begin
  assume s P R Q S h1 h2;
  refine h1 (λ hq,
    pi_to_♢h (λ v, P v ⇒ R v)
      (λ v hpv, ♢h_to_pi (λ v', P v' ⇒ Q ⇒ R v') h2 v hpv hq))
end;

// NRM5: H ⊢ ♢x · (P ∧ Q ⇒ R) ⇒ S → H ⊢ ♢x · (P ⇒ Q ⇒ R) ⇒ S
opaque symbol NRM5 [s] [P Q R : HT s → Prop] [S : Prop]
  : π ((`♢h v, ⋀_snoc (P v) (Q v) ⇒ R v) ⇒ S)
  → π ((`♢h v, P v ⇒ Q v ⇒ R v) ⇒ S) ≔
begin
  assume s P Q R S h1 h2;
  refine h1 (pi_to_♢h (λ v, ⋀_snoc (P v) (Q v) ⇒ R v)
    (λ v hpq, ♢h_to_pi (λ v', P v' ⇒ Q v' ⇒ R v') h2 v
                (⋀₂_hd hpq) (⋀₂_snd hpq)))
end;

// NRM6: H ⊢ ♢x · (R ⇒ P) ⇒ (♢x · (R ⇒ Q) ⇒ S) → H ⊢ ♢x · (R ⇒ P ∧ Q) ⇒ S
opaque symbol NRM6 [s] [Qs : HT s → 𝕃* o] [P R : HT s → Prop] [S : Prop]
  : π ((`♢h v, R v ⇒ ⋀ (Qs v)) ⇒ ((`♢h v, R v ⇒ P v) ⇒ S))
  → π ((`♢h v, R v ⇒ ⋀ (Qs v ∷ P v)) ⇒ S) ≔
begin
  assume s qs P R S h1 h2;
  refine h1
    (pi_to_♢h (λ v, R v ⇒ ⋀ (qs v))
      (λ v hr, ⋀_init (♢h_to_pi (λ v', R v' ⇒ ⋀ (qs v' ∷ P v')) h2 v hr)))
    (pi_to_♢h (λ v, R v ⇒ P v)
      (λ v hr, ⋀_last (♢h_to_pi (λ v', R v' ⇒ ⋀ (qs v' ∷ P v')) h2 v hr)))
end;

// NRM7: H ⊢ (♢x · P) ⇒ ((♢x · Q) ⇒ S) → H ⊢ ♢x · (P ∧ Q) ⇒ S
opaque symbol NRM7 [s] [Qs : HT s → 𝕃* o] [P : HT s → Prop] [S : Prop]
  : π ((`♢h v, ⋀ (Qs v))
        ⇒ ((`♢h v, P v) ⇒ S))
  → π ((`♢h v : HT s, ⋀ (Qs v ∷ P v)) ⇒ S) ≔
begin
  assume s qs P S h1 h2;
  refine h1
    (pi_to_♢h (λ v, ⋀ (qs v))
      (λ v, ⋀_init (♢h_to_pi (λ v', ⋀ (qs v' ∷ P v')) h2 v)))
    (pi_to_♢h (λ v, P v)
      (λ v, ⋀_last (♢h_to_pi (λ v', ⋀ (qs v' ∷ P v')) h2 v)))
end;

// ---- NRM8-9: compound↔mixed binders (split with htake/hdrop; seed ports) ----

// NRM8: `(♢(x,y) · Q) ⇒ S` ← `(♢x · ∀y · Q) ⇒ S`.
opaque symbol NRM8 [s t] [Q : HT s → HT t → Prop] [S : Prop]
  : π ((`♢h v : HT (s ++ₛ t), Q (htake [s] [t] v) (hdrop [s] [t] v)) ⇒ S)
  → π ((`♢h x : HT s, `!!h y : HT t, Q x y) ⇒ S) ≔
begin
  assume s t Q S h hnested;
  refine h (pi_to_♢h (λ v, Q (htake [s] [t] v) (hdrop [s] [t] v))
    (λ v, !!h_to_pi (λ y, Q (htake [s] [t] v) y)
            (♢h_to_pi (λ x, `!!h y : HT t, Q x y) hnested (htake [s] [t] v))
            (hdrop [s] [t] v)))
end;

// NRM9: `(♢(x,y) · (P ⇒ Q)) ⇒ S` ← `(♢x · (P ⇒ ∀y · Q)) ⇒ S`, y not free in P.
opaque symbol NRM9 [s t] [P : HT s → Prop] [Q : HT s → HT t → Prop] [S : Prop]
  : π ((`♢h v : HT (s ++ₛ t),
         P (htake [s] [t] v) ⇒ Q (htake [s] [t] v) (hdrop [s] [t] v)) ⇒ S)
  → π ((`♢h x : HT s, P x ⇒ (`!!h y : HT t, Q x y)) ⇒ S) ≔
begin
  assume s t P Q S h hnested;
  refine h (pi_to_♢h (λ v, P (htake [s] [t] v) ⇒ Q (htake [s] [t] v) (hdrop [s] [t] v))
    (λ v hp, !!h_to_pi (λ y, Q (htake [s] [t] v) y)
               (♢h_to_pi (λ x, P x ⇒ (`!!h y : HT t, Q x y)) hnested (htake [s] [t] v) hp)
               (hdrop [s] [t] v)))
end;

// ---- NRM10-15: Implication / negation under `♢` and `♡` ----

// NRM10: H ⊢ ♡x · ¬(P ∧ Q) ⇒ R → H ⊢ ♢x · (P ∧ Q ⇒ ⊥) ⇒ R
opaque symbol NRM10 [s] [Ps : HT s → 𝕃* o] [Q : HT s → Prop] [R : Prop]
  : π ((`♡h v, ¬ ⋀ (Ps v ∷ Q v)) ⇒ R)
  → π ((`♢h v, ⋀ (Ps v ∷ Q v) ⇒ ⊥) ⇒ R) ≔
begin
  assume s Ps Q R h1 h2;
  refine h1 (pi_to_♡h (λ v, ¬ ⋀ (Ps v ∷ Q v))
    (λ v hpq, ♢h_to_pi (λ v', ⋀ (Ps v' ∷ Q v') ⇒ ⊥) h2 v hpq))
end;

// NRM11: H ⊢ ♡x · ¬(⊤ ∧ P) ⇒ R → H ⊢ ♢x · (P ⇒ ⊥) ⇒ R
opaque symbol NRM11 [s] [P : HT s → Prop] [R : Prop]
  : π ((`♡h v, ¬ (⋀_snoc ⊤ (P v))) ⇒ R)
  → π ((`♢h v, P v ⇒ ⊥) ⇒ R) ≔
begin
  assume s P R h1 h2;
  refine h1 (pi_to_♡h (λ v, ¬ ⋀ (∎ ∷ ⊤ ∷ P v))
    (λ v htpv, ♢h_to_pi (λ v', P v' ⇒ ⊥) h2 v (⋀₂_snd htpv)))
end;

// NRM12: H ⊢ ♡x · ¬(P ∧ Q) ⇒ R → H ⊢ ♢x · (P ⇒ ¬Q) ⇒ R
opaque symbol NRM12 [s] [P Q : HT s → Prop] [R : Prop]
  : π ((`♡h v, ¬ ⋀_snoc (P v) (Q v)) ⇒ R)
  → π ((`♢h v, P v ⇒ ¬ (Q v)) ⇒ R) ≔
begin
  assume s P Q R h1 h2;
  refine h1 (pi_to_♡h (λ v, ¬ ⋀ (∎ ∷ P v ∷ Q v))
    (λ v hpq, ♢h_to_pi (λ v', P v' ⇒ ¬ (Q v')) h2 v
                (⋀₂_hd hpq) (⋀₂_snd hpq)))
end;

// NRM13: H ⊢ ♡x · ¬(P ∧ ¬Q) ⇒ R → H ⊢ ♢x · (P ⇒ Q) ⇒ R
opaque symbol NRM13 [s] [P Q : HT s → Prop] [R : Prop]
  : π ((`♡h v, ¬ ⋀_snoc (P v) (¬ Q v)) ⇒ R)
  → π ((`♢h v, P v ⇒ Q v) ⇒ R) ≔
begin
  assume s P Q R h1 h2;
  refine h1 (pi_to_♡h (λ v, ¬ ⋀ (∎ ∷ P v ∷ ¬ (Q v)))
    (λ v hc, (⋀₂_snd hc) (♢h_to_pi (λ v', P v' ⇒ Q v') h2 v (⋀₂_hd hc))))
end;

// NRM14: H ⊢ ♡x · ¬(⊤ ∧ P) ⇒ R → H ⊢ (♢x · ¬P) ⇒ R
opaque symbol NRM14 [s] [P : HT s → Prop] [R : Prop]
  : π ((`♡h v, ¬ ⋀_snoc ⊤ (P v)) ⇒ R)
  → π ((`♢h v, ¬ (P v)) ⇒ R) ≔
begin
  assume s P R h1 h2;
  refine h1 (pi_to_♡h (λ v, ¬ ⋀ (∎ ∷ ⊤ ∷ P v))
    (λ v htpv, ♢h_to_pi (λ v', ¬ (P v')) h2 v (⋀₂_snd htpv)))
end;

// NRM15: H ⊢ ♡x · ¬(⊤ ∧ ¬P) ⇒ R → H ⊢ (♢x · P) ⇒ R
opaque symbol NRM15 [s] [P : HT s → Prop] [R : Prop]
  : π ((`♡h v, ¬ ⋀_snoc ⊤ (¬ P v)) ⇒ R)
  → π ((`♢h v, P v) ⇒ R) ≔
begin
  assume s P R h1 h2;
  refine h1 (pi_to_♡h (λ v, ¬ ⋀ (∎ ∷ ⊤ ∷ ¬ (P v)))
    (λ v htnpv, (⋀₂_snd htnpv) (♢h_to_pi P h2 v)))
end;

// ---- NRM16-19: Universal-instantiation patterns ----

// NRM16: ∀x.P in H; Q → H ⊢ (♡x · P) ⇒ Q
opaque symbol NRM16 [s] [P : HT s → Prop] [Q : Prop]
  : π (`!!h v, P v) → π Q → π ((`♡h v, P v) ⇒ Q) ≔
begin assume s P Q hp hq ht; refine hq end;

// NRM17: NRM16 with extra spec-level equality side-conditions (collapses to NRM16).
opaque symbol NRM17 [s] [P : HT s → Prop] [Q : Prop]
  : π (`!!h v, P v) → π Q → π ((`♡h v, P v) ⇒ Q) ≔
begin assume s P Q hp hq ht; refine hq end;

// NRM18: ∀x · ¬(⊤ ∧ ¬P) in H; [x:=E]P = R → H ⊢ ♡y · ¬(⊤ ∧ R) ⇒ Q
opaque symbol NRM18 [s] [P : HT s → Prop] [R Q : Prop] (v : HT s)
  : π (`!!h u, ¬ ⋀_snoc ⊤ (¬ P u))
  → π (P v = R)
  → π ((`♡h _ : HT s, ¬ ⋀_snoc ⊤ R) ⇒ Q) ≔
begin
  assume s P R Q v hp heq h;
  have hpv : π (P v)
    { refine ¬¬ₑ (P v) _;
      assume hnpv;
      refine !!h_to_pi (λ u, ¬ ⋀ (∎ ∷ ⊤ ∷ ¬ (P u))) hp v (⋀₂_intro ⊤ᵢ hnpv) };
  have hr : π R { rewrite left heq; refine hpv };
  refine ⊥ₑ (♡h_to_pi (λ _ : HT s, ¬ ⋀ (∎ ∷ ⊤ ∷ R)) h (@hinh s)
              (⋀₂_intro ⊤ᵢ hr))
end;

// NRM19: P in H; [x:=E]R = P → H ⊢ ♡x · ¬(⊤ ∧ R) ⇒ Q
opaque symbol NRM19 [s] [Q : Prop] [R : HT s → Prop] (v : HT s)
  : π (R v)
  → π ((`♡h u, ¬ ⋀_snoc ⊤ (R u)) ⇒ Q) ≔
begin
  assume s Q R v hr hf;
  refine ⊥ₑ (♡h_to_pi (λ u, ¬ ⋀ (∎ ∷ ⊤ ∷ R u)) hf v (⋀₂_intro ⊤ᵢ hr))
end;
