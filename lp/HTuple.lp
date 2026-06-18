// HTuple.lp — PROBE: heterogeneous (telescope-indexed) tuples for a polymorphic
// pp2lp encoding, and ports of the quantifier/normalisation rules that ride on
// them.  Where B.lp's `Tuple n` is a homogeneous n-tuple of τ ι, here a tuple is
// indexed by a TELESCOPE (a snoc list of Set codes), so each slot has its own
// type — exactly what B's binder-merge over mixed-type binders needs.
//
// As with B.lp's take/drop, the split helpers carry their telescopes explicitly
// (`htake [s] [t] v`): HT (s ++ₛ t) does not reveal s, t to unification.
//
// Res / res_tm / res_eq / =⇒ / ≤ / int / bool come from Prelude (B + Stdlib).
require open pp2lp.Prelude;

// ===========================================================================
// Telescope + heterogeneous tuple
// ===========================================================================

// A telescope: a snoc list of Set codes, one per binder slot.
constant symbol SL : TYPE;
constant symbol ◇ : SL;                       // empty
constant symbol ⊙ : SL → Set → SL;            // snoc a code on the right
notation ⊙ infix left 5;

// The tuple itself, indexed by its telescope.
inductive HT : SL → TYPE ≔
  | hunit : HT ◇
  | hcons [s] [a] : HT s → τ a → HT (s ⊙ a);

// Set code at slot k (0 = rightmost / most-recently-appended).
symbol code_at : ℕ → SL → Set;
rule code_at (+1 $k) ($s ⊙ _)  ↪ code_at $k $s
with code_at  _0     ($s ⊙ $a) ↪ $a;

// DEPENDENT projection: result type is the code at that slot.
symbol hprj [s] (k : ℕ) (_ : HT s) : τ (code_at k s);
rule hprj (+1 $k) (hcons $t _) ↪ hprj $k $t
with hprj  _0     (hcons _ $x) ↪ $x;

// ===========================================================================
// Telescope split (binder-merge plumbing)
// ===========================================================================

// Telescope concatenation (right-recursive, snoc-style): s's codes then t's.
symbol ++ₛ : SL → SL → SL; notation ++ₛ infix left 5;
rule $s ++ₛ ◇          ↪ $s
with $s ++ₛ ($t ⊙ $a)  ↪ ($s ++ₛ $t) ⊙ $a;

// htake keeps the LEFT telescope s; hdrop keeps the RIGHT telescope t.
// Each recurses on t, so HT (s ++ₛ t) is in hcons-form whenever t is non-empty.
symbol htake [s t] : HT (s ++ₛ t) → HT s;
rule htake [_]  [◇]       $v           ↪ $v
with htake [$s] [$t ⊙ _] (hcons $w _)  ↪ htake [$s] [$t] $w;

symbol hdrop [s t] : HT (s ++ₛ t) → HT t;
rule hdrop [_]  [◇]       _            ↪ hunit
with hdrop [$s] [$t ⊙ _] (hcons $w $y) ↪ hcons (hdrop [$s] [$t] $w) $y;

// ===========================================================================
// n-ary quantifiers over HT  (rigid, mirroring B.lp's !! / ♢)
// ===========================================================================

constant symbol !!h [s] : (HT s → Prop) → Prop;
notation !!h quantifier;
constant symbol pi_to_!!h [s] (P : HT s → Prop) : (Π v : HT s, π (P v)) → π (`!!h v, P v);
constant symbol !!h_to_pi [s] (P : HT s → Prop) : π (`!!h v, P v) → Π v : HT s, π (P v);

// ♢h : goal-side normalisation universal — semantically !!h, proof-search role.
symbol ♢h [s] : (HT s → Prop) → Prop ≔ !!h;
notation ♢h quantifier;
constant symbol pi_to_♢h [s] (P : HT s → Prop) : (Π v : HT s, π (P v)) → π (`♢h v, P v);
constant symbol ♢h_to_pi [s] (P : HT s → Prop) : π (`♢h v, P v) → Π v : HT s, π (P v);

// ===========================================================================
// Ported rules  (cf. lp/rules/All.lp, lp/rules/Nrm.lp — Tuple n → HT s)
// ===========================================================================

// ALL8 — universal introduction.
opaque symbol ALL8h [s] [P : HT s → Prop]
  : (Π v : HT s, π (P v)) → π (`!!h v, P v)
  ≔ λ f, pi_to_!!h _ f;

// ALL7 — result-consuming form.  Res is over Prop, so it is reused verbatim.
opaque symbol ALL7h [s] [P : HT s → Prop] [Q : Prop]
  (ρ : Π v : HT s, Res (P v))
  : π ((`♢h v, res_tm (ρ v)) ⇒ Q) → π ((`!!h v, P v) ⇒ Q) ≔
begin
  assume s P Q ρ h_after h_P;
  refine h_after (pi_to_♢h (λ v, res_tm (ρ v))
    (λ v, =⇒ (res_eq (ρ v)) (!!h_to_pi P h_P v)))
end;

// ALL3 — compound↔nested merge (curried), §A.7 regroupement.  Merges two
// binders over DIFFERENT telescopes s, t into one over s ++ₛ t.
opaque symbol ALL3h [s t] [P : HT s → HT t → Prop] [R : Prop]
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

// NRM8 — compound↔mixed binder split.  s, t may be different-typed telescopes.
opaque symbol NRM8h [s t] [Q : HT s → HT t → Prop] [S : Prop]
  : π ((`♢h v : HT (s ++ₛ t), Q (htake [s] [t] v) (hdrop [s] [t] v)) ⇒ S)
  → π ((`♢h x : HT s, `!!h y : HT t, Q x y) ⇒ S) ≔
begin
  assume s t Q S h hnested;
  refine h (pi_to_♢h (λ v, Q (htake [s] [t] v) (hdrop [s] [t] v))
    (λ v, !!h_to_pi (λ y, Q (htake [s] [t] v) y)
            (♢h_to_pi (λ x, `!!h y : HT t, Q x y) hnested (htake [s] [t] v))
            (hdrop [s] [t] v)))
end;

// NRM9 — split with a guarding antecedent P (y not free in P).
opaque symbol NRM9h [s t] [P : HT s → Prop] [Q : HT s → HT t → Prop] [S : Prop]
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

// ===========================================================================
// Mixed-type compound binders (the payoff)
// ===========================================================================

// A compound binder whose slot 1 is an INTEGER and slot 0 is a BOOLEAN.
// hprj projects each at its own type: hprj 1 : ℤ (so ≤ applies), hprj 0 : 𝔹.
opaque symbol mixed_demo :
  π (`!!h v : HT (◇ ⊙ int ⊙ bool),
       ((hprj (+1 _0) v ≤ hprj (+1 _0) v) ∧ (hprj _0 v = hprj _0 v))) ≔
begin
  refine pi_to_!!h _ _; assume v;
  refine ∧ᵢ (≤_refl (hprj (+1 _0) v)) (eq_refl (hprj _0 v))
end;

// ALL3h merging an ℤ-binder with a 𝔹-binder: (◇⊙int) ++ₛ (◇⊙bool) = ◇⊙int⊙bool.
opaque symbol all3_mixed_demo
  [P : HT (◇ ⊙ int) → HT (◇ ⊙ bool) → Prop] [R : Prop]
  : π ((`!!h v : HT ((◇ ⊙ int) ++ₛ (◇ ⊙ bool)),
         P (htake [◇ ⊙ int] [◇ ⊙ bool] v) (hdrop [◇ ⊙ int] [◇ ⊙ bool] v)) ⇒ R)
  → π ((`!!h w : HT (◇ ⊙ int), `!!h y : HT (◇ ⊙ bool), P w y) ⇒ R) ≔
begin assume P R h; refine ALL3h h end;

// NRM8h splitting a nested mixed binder over an ℤ-telescope and a 𝔹-telescope.
opaque symbol nrm8_mixed_demo
  [Q : HT (◇ ⊙ int) → HT (◇ ⊙ bool) → Prop] [S : Prop]
  : π ((`♢h v : HT ((◇ ⊙ int) ++ₛ (◇ ⊙ bool)),
         Q (htake [◇ ⊙ int] [◇ ⊙ bool] v) (hdrop [◇ ⊙ int] [◇ ⊙ bool] v)) ⇒ S)
  → π ((`♢h x : HT (◇ ⊙ int), `!!h y : HT (◇ ⊙ bool), Q x y) ⇒ S) ≔
begin assume Q S h; refine NRM8h h end;
