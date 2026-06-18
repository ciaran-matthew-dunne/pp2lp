// Universal quantifier rules (§A.7–8) — typed encoding (MIGRATION.md 2.3).
//
// Tuple n → HT s; !!→!!h, ♢→♢h, ♡→♡h; pi_to_!!→pi_to_!!h, !!_to_pi→!!h_to_pi,
// !!_cong→!!h_cong, ♢_eq_!!→♢h_eq_!!h, ♡_eq_!!→♡h_eq_!!h.  ALL3/ALL7/ALL8 are the
// seed HTuple.lp ports (validated), renamed to the plain rule names the emitter
// targets.
//
// DEFERRED: the split-one-binder rules ALL1/ALL2/ALL4 + nested_to_compound (old
// `Tuple (+1 n)` with `w ⨾ prj 0 y`).  In HT these are a special case of the
// curried merge ALL3 (telescope s ⊙ a = s ++ₛ (◇ ⊙ a)); and per the binder-merge
// note the emitter pre-merges binders (flatten_binds), so the nested form may
// never be emitted.  Design + port in a later 2.3 slice.
require open pp2lp.typed.rules.Res;

// ALL3: (∀(x,y)·P) ⇒ R → (∀x·∀y·P) ⇒ R   (§A.7 regroupement, curried merge).
opaque symbol ALL3 [s t] [P : HT s → HT t → Prop] [R : Prop]
  : π ((`!!h v : HT (s ++ₛ t), P (htake [s] [t] v) (hdrop [s] [t] v)) ⇒ R)
  → π ((`!!h w : HT s, `!!h y : HT t, P w y) ⇒ R) ≔
begin
  assume s t P R h hn;
  refine h _;
  refine pi_to_!!h _ _; assume v;
  refine !!h_to_pi (λ y, P (htake [s] [t] v) y)
           (!!h_to_pi (λ w, `!!h y : HT t, P w y) hn (htake [s] [t] v))
           (hdrop [s] [t] v)
end;

// ALL5: H ⊢ ∀-block, ¬P ⇒ R → H ⊢ ¬(∀-block, P) ⇒ R  (x not free in R).
opaque symbol ALL5 [s] [P : HT s → Prop] [R : Prop]
  : π (`!!h v, ¬ (P v) ⇒ R)
  → π (¬ (`!!h v, P v) ⇒ R) ≔
begin
  assume s P R h1 h2;
  refine ¬¬ₑ R _;
  assume hnr;
  refine h2 (pi_to_!!h P (λ v,
    ¬¬ₑ (P v) (λ hnpv, hnr (!!h_to_pi (λ v, ¬ (P v) ⇒ R) h1 v hnpv))))
end;

// ALL6: H ⊢ (∀-block, P) ⇒ ⊥ → H ⊢ ¬(∀-block, P)  (¬Q ≡ Q ⇒ ⊥ in HOAS).
opaque symbol ALL6 [s] [P : HT s → Prop]
  : π ((`!!h v, P v) ⇒ ⊥) → π (¬ (`!!h v, P v)) ≔
begin assume s P h; refine h end;

// ALL7: result-based form (per-tuple Res chain ρ + ♢ continuation).
opaque symbol ALL7 [s] [P : HT s → Prop] [Q : Prop]
  (ρ : Π v : HT s, Res (P v))
  : π ((`♢h v, res_tm (ρ v)) ⇒ Q) → π ((`!!h v, P v) ⇒ Q) ≔
begin
  assume s P Q ρ h_after h_P;
  refine h_after (pi_to_♢h (λ v, res_tm (ρ v))
    (λ v, =⇒ (res_eq (ρ v)) (!!h_to_pi P h_P v)))
end;

// ALL8: H ⊢ P → H ⊢ ∀-block, P  (universal introduction).
opaque symbol ALL8 [s] [P : HT s → Prop]
  : (Π v : HT s, π (P v)) → π (`!!h v, P v)
  ≔ λ f, pi_to_!!h _ f;

// ALL9: H, (∀-block, T) ⊢ Q → H ⊢ (♡-block, T) ⇒ Q.
opaque symbol ALL9 [s] [T : HT s → Prop] [Q : Prop]
  : (π (`!!h v, T v) → π Q)
  → π ((`♡h v, T v) ⇒ Q) ≔
begin
  assume s T Q h hheart;
  refine h (=⇒ (♡h_eq_!!h T) hheart)
end;

// ---- `_1` (Result-form) variants — §8.13 ----
// (The merge `_1` forms ALL1_1–ALL5_1 are not ported — see the DEFERRED note.)

symbol ALL6_1 [s] [P : HT s → Prop]
  (r : Res ((`!!h v, P v) ⇒ ⊥))
  : Res (¬ (`!!h v, P v))
  ≔ mk_1 (res_tm r) (res_eq r);

symbol ALL7_1 [s] [P : HT s → Prop] [Q : Prop]
  (ρ : Π v : HT s, Res (P v))
  (r : Res ((`♢h v, res_tm (ρ v)) ⇒ Q))
  : Res ((`!!h v, P v) ⇒ Q) ≔
begin
  assume s P Q ρ r;
  refine mk_1 (res_tm r) _;
  have h1 : π ((`!!h v, P v) = (`♢h v, res_tm (ρ v)))
    { refine eq_trans (!!h_cong (λ v, res_eq (ρ v)))
        (eq_sym (♢h_eq_!!h (λ v, res_tm (ρ v)))) };
  have h2 : π (((`!!h v, P v) ⇒ Q) = ((`♢h v, res_tm (ρ v)) ⇒ Q))
    { rewrite h1; reflexivity };
  refine eq_trans h2 (res_eq r)
end;

symbol ALL8_1 [s] [P : HT s → Prop]
  (ρ : Π v : HT s, Res (P v)) : Res (`!!h v, P v)
  ≔ mk_1 (`!!h v, res_tm (ρ v))
           (!!h_cong (λ v, res_eq (ρ v)));

symbol ALL9_1 [s] [T : HT s → Prop] [Q : Prop]
  (r : Res Q) : Res ((`♡h v, T v) ⇒ Q)
  ≔ mk_1 ((`!!h v, T v) ⇒ res_tm r)
          (eq_trans (imp_cong_l (♡h_eq_!!h T)) (imp_cong_r (res_eq r)));
