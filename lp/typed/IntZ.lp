// IntZ.lp — native-ℤ arithmetic foundation for the typed encoding
//   (MIGRATION.md 1.4).  Ports the arith lemmas from native_int.lp / lemmas/
//   Int.lp to NATIVE ℤ: there is no `INT` membership predicate and no
//   from_int/to_int retraction — integers ARE Stdlib.Z's ℤ (τ int ↪ ℤ), so the
//   former `π (… ϵ INT)` premises simply VANISH and the proofs are Stdlib.Z facts.
//
// These pure-ℤ helpers (Z_*) are exactly lemmas/Int.lp's, which only ever used
// Stdlib.Z symbols (the τ ι laws merely refined them via to_int).  The AR1–13
// RULE family that builds on them is Phase 2.5 (rules), not here.
require open pp2lp.typed.Codes Stdlib.Eq;

// ---- additive identities (refl since Z.+ reduces on a 0 on the right) -------
opaque symbol z0r (x : ℤ) : π (x + 0 = x) ≔ begin assume x; reflexivity end;
opaque symbol z0l (x : ℤ) : π (0 + x = x) ≔
begin assume x; rewrite +_com 0 x; refine z0r x end;

// ---- linear ℤ helpers (the AR rule family in 2.5 refines these) ------------
opaque symbol Z_add_leq_l (a b c : ℤ) : π (a ≤ b) → π ((c + a) ≤ (c + b)) ≔
begin
  assume a b c h; rewrite +_com c a; rewrite +_com c b;
  refine ≤_compat_add a b c h
end;

opaque symbol Z_leq_succ (a : ℤ) : π (a ≤ (a + 1)) ≔
begin
  assume a; have h01 : π (0 ≤ 1) { assume k; refine k };
  rewrite +_com a 1; refine ≤_compat_add 0 1 a h01
end;

opaque symbol Z_neg_add (b : ℤ) : π ((— b) + b = 0) ≔
begin assume b; rewrite +_com (— b) b; refine -_same b end;

opaque symbol Z_sub_add (a b : ℤ) : π ((a + (— b)) + b = a) ≔
begin
  assume a b; rewrite +_assoc a (— b) b; rewrite +_com (— b) b;
  rewrite -_same b; reflexivity
end;

opaque symbol Z_sub_leq (a b : ℤ) : π (a ≤ b) → π ((a + (— b)) ≤ 0) ≔
begin assume a b h; rewrite left (-_same b); refine ≤_compat_add a b (— b) h end;

opaque symbol Z_leq_of_sub (a b : ℤ) : π ((a + (— b)) ≤ 0) → π (a ≤ b) ≔
begin assume a b h; rewrite left (Z_sub_add a b); refine ≤_compat_add (a + (— b)) 0 b h end;

opaque symbol Z_neg_leq (a : ℤ) : π ((— a) ≤ 0) → π (0 ≤ a) ≔
begin assume a h; rewrite left (Z_neg_add a); refine ≤_compat_add (— a) 0 a h end;

// ---- the three former `ϵ INT`-guarded laws, now UNCONDITIONAL --------------
// (lemmas/Int.lp's neg_neg / add_zero / leq_antisym carried `π (… ϵ INT)`
//  premises; on native ℤ they are direct Stdlib.Z facts — the typing IS the type.)
opaque symbol neg_neg_Z (x : ℤ) : π (— — x = x) ≔
begin assume x; refine —_idem x end;

opaque symbol add_zero_Z (x : ℤ) : π (x + 0 = x) ≔
begin assume x; refine z0r x end;

opaque symbol leq_antisym_Z (x y : ℤ) : π (x ≤ y) → π (y ≤ x) → π (x = y) ≔
begin assume x y hxy hyx; refine ≤_antisym x y hxy hyx end;

// ---- extensions for the AR family (2.5): discreteness, sum, refutation -------

// Sum of two non-positives is non-positive.
opaque symbol Z_add_leq_zero (x y : ℤ) : π (x ≤ 0) → π (y ≤ 0) → π (x + y ≤ 0) ≔
begin
  assume x y hx hy;
  have h0y : π ((0 + y) ≤ 0) { rewrite z0l y; refine hy };
  refine ≤_trans (x + y) (0 + y) 0 (≤_compat_add x 0 y hx) h0y
end;

// ¬(1 ≤ 0): `≤` is ¬(istrue(isGt …)), so 1 ≤ 0 reduces to ⊤ → ⊥.
opaque symbol Z_one_not_leq_zero : π (¬ (1 ≤ 0)) ≔
begin assume h; refine h ⊤ᵢ end;

// Discreteness: nothing strictly between 0 and 1 (compare H p is never Gt).
opaque symbol one_le_pos (p : ℙ) : π ((Zpos H) ≤ (Zpos p)) ≔
begin
  induction
  { assume q ih k; refine k }
  { assume q ih k; refine k }
  { assume k; refine k }
end;

opaque symbol Z_discrete (z : ℤ) : π (¬ (z ≤ 0)) → π (1 ≤ z) ≔
begin
  induction
  { assume h; refine ⊥ₑ (h _); assume k; refine k }
  { assume p h; refine one_le_pos p }
  { assume p h; refine ⊥ₑ (h _); assume k; refine k }
end;
