// native_int.lp — PROBE for the polymorphic-encoding experiment.
//
// Port the integer machinery that today forces synthesized typing hypotheses
// (ϵ INT premises, from_int_in_int/neg_in_int evidence, from_int reorder proofs)
// to NATIVE ℤ (Stdlib.Z), where the "typing hypothesis" simply IS the Lambdapi
// type.  Reference goal: claude/z4_ar13_squeeze  ::  1 <= x & x <= 1 => x = 1.
//
// Prelude transitively opens Stdlib.Z (≤, +, —, 0, 1, ≤_antisym, —_idem, +_com,
// +_assoc, -_same) and lemmas/Int.lp (Z_neg_add, Z_leq_of_sub).  B.lp's own
// integer ops are the *named* plus/neg/leq, so there is no clash with Z's +/—/≤.
require open pp2lp.Prelude;

// ---- additive identities (refl if Z.+ reduces on Z0; else via +_com) --------
opaque symbol z0r (x : ℤ) : π (x + 0 = x) ≔ begin assume x; reflexivity end;
opaque symbol z0l (x : ℤ) : π (0 + x = x) ≔ begin assume x; rewrite +_com 0 x; refine z0r x end;

// ===========================================================================
// (1) The three ϵ INT-guarded lemmas of lemmas/Int.lp become UNCONDITIONAL.
//     Each currently carries a `π (… ϵ INT)` premise the emitter must supply.
// ===========================================================================

//  lemmas/Int.lp:  neg_neg (x) (hx : π (x ϵ INT)) : π (neg (neg x) = x)
opaque symbol neg_neg_Z (x : ℤ) : π (— — x = x) ≔
begin assume x; refine —_idem x end;

//  lemmas/Int.lp:  add_zero (x) (hx : π (x ϵ INT)) : π (plus x 𝟎 = x)
opaque symbol add_zero_Z (x : ℤ) : π (x + 0 = x) ≔
begin assume x; refine z0r x end;

//  lemmas/Int.lp:  leq_antisym (x y) (hx hy : π (… ϵ INT)) : leq x y → leq y x → x = y
opaque symbol leq_antisym_Z (x y : ℤ) : π (x ≤ y) → π (y ≤ x) → π (x = y) ≔
begin assume x y hxy hyx; refine ≤_antisym x y hxy hyx end;

// ===========================================================================
// (2) Port the AR rules z4_ar13_squeeze uses.  Compare lp/rules/Arith.lp:
//     AR8 carries (hai hbi hci : π (… ϵ INT)); AR9/AR12 are τ ι-typed.
// ===========================================================================

//  rules/Arith.lp AR9  (E F : τ ι): π (E = F) → ((leq F 𝟎) ⇒ R) → ((leq E 𝟎) ⇒ R)
opaque symbol AR9z [E : ℤ] (F : ℤ) [R : Prop]
  : π (E = F) → π ((F ≤ 0) ⇒ R) → π ((E ≤ 0) ⇒ R) ≔
begin assume E F R heq hf h; refine hf _; rewrite left heq; refine h end;

//  rules/Arith.lp AR12 (a b : τ ι): (π (leq a b) → π P) → π ((leq a b) ⇒ P)
opaque symbol AR12z [a b : ℤ] [P : Prop]
  : (π (a ≤ b) → π P) → π ((a ≤ b) ⇒ P) ≔
begin assume a b P h1 h2; refine h1 h2 end;

//  rules/Arith.lp AR8 — the antisymmetry closer.  ORIGINAL signature:
//    AR8 (a : τ ι) [b c] [R] (hai : π (a ϵ INT)) (hbi : π (b ϵ INT)) (hci : π (c ϵ INT))
//      : π ((minus a b) ≪ 𝟎) → π ((plus a c) = 𝟎)
//      → π ((b = a) ⇒ ((leq (plus c b) 𝟎) ⇒ R)) → π ((leq (plus c b) 𝟎) ⇒ R)
//  Native ℤ: the three ϵ INT premises are GONE; the body uses Stdlib.Z directly.
opaque symbol AR8z (a : ℤ) [b c : ℤ] [R : Prop]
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

// ===========================================================================
// (3) Reconstruct claude/z4_ar13_squeeze over native ℤ.
// ===========================================================================

// (3a) The ORIGINAL goal, x bound at ℤ.  The emitted version needs a header
//      premise  `_it_1_0 : Π u : Tuple (to_nat 1), π ((prj (to_nat 0) u) ϵ INT)`
//      AND a `delta_ex : τ ι` well-definedness witness.  Here x : ℤ IS the
//      typing and ℤ values are always defined, so BOTH vanish — the proof is
//      one line with no hypothesis to discharge.
opaque symbol z4_ar13_squeeze_native (x : ℤ) : π (((1 ≤ x) ∧ (x ≤ 1)) ⇒ x = 1) ≔
begin assume x h; refine leq_antisym_Z x 1 (∧ₑ₂ h) (∧ₑ₁ h) end;

// (3b) The AR8 step exactly as the emitter used it (a = 1, b = x, c = −1).
//      Emitted call (abridged):
//        AR8 _ (from_int_in_int 1) (_it_1_0 _x1) (neg_in_int 𝟏) _h3
//            (eq_trans (eq_trans (add_cong …) …) (eq_trans (add_comm …) (neg_add …)))  _
//      i.e. three ϵ INT evidence args + a ~40-node from_int reorder proving
//      1 + (−1) = 0.  Native ℤ: no evidence args, and the reorder is reflexivity.
opaque symbol ar8_step_native (x : ℤ) [R : Prop]
  : π ((1 + — x) ≤ 0)
  → π ((x = 1) ⇒ (((— 1 + x) ≤ 0) ⇒ R))
  → π (((— 1 + x) ≤ 0) ⇒ R) ≔
begin
  assume x R h13 hR;
  refine @AR8z 1 x (— 1) R h13 _ hR;
  reflexivity                  // ← replaces the ~40-node from_int eq_trans (1 + −1 ≡ 0)
end;
