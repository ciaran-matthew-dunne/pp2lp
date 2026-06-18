// Mem.lp — typed membership, pairs, and function application (MIGRATION.md 1.2).
//
// Membership IS application: with S : τ(pow a) = (τ a → Prop), `x ϵ S` is `S x`.
// This stratifies for free — ℙ(ℙ(a)) is pow (pow a), etc.  Pairs get projections
// and the (proved) injectivity/congruence over the ↦ constructor from Codes.lp.
// `eapp` (a relation applied as a function) and `set_ext` are postulated exactly
// as the old uni-typed tower postulates them — uninterpreted / extensionality.
require open pp2lp.typed.Codes Stdlib.Eq Stdlib.FOL;

// ---- typed membership: x ϵ S  ≔  S x ---------------------------------------
symbol ϵ [a] (x : τ a) (S : τ (pow a)) : Prop ≔ S x;
notation ϵ infix 5;

// ---- pair projections (reduce on the ↦ constructor) ------------------------
symbol fst [a b] : τ (prod a b) → τ a;
symbol snd [a b] : τ (prod a b) → τ b;
rule fst ($x ↦ _) ↪ $x
with snd (_ ↦ $y) ↪ $y;

// ---- pairing is congruent and injective (proved, not postulated) -----------
opaque symbol pair_cong [a b] (p q : τ a) (r s : τ b)
  : π (p = q) → π (r = s) → π ((p ↦ r) = (q ↦ s)) ≔
begin
  assume a b p q r s hpq hrs;
  rewrite hpq; rewrite hrs; reflexivity
end;

opaque symbol pair_inj [a b] (p q : τ a) (r s : τ b)
  : π ((p ↦ r) = (q ↦ s)) → π ((p = q) ∧ (r = s)) ≔
begin
  assume a b p q r s h;
  // fst/snd reduce on the constructor, so each inner `have` already has the
  // wanted (reduced) type p = q / r = s.
  have epq : π (p = q)
    { have e : π (fst (p ↦ r) = fst (q ↦ s)) { rewrite h; reflexivity }; refine e };
  have ers : π (r = s)
    { have e : π (snd (p ↦ r) = snd (q ↦ s)) { rewrite h; reflexivity }; refine e };
  refine ∧ᵢ epq ers
end;

// ---- set extensionality (postulated — no funext in Stdlib, as in B.lp) -----
symbol set_ext [a] (A B : τ (pow a)) :
  π ((A = B) ⇔ (`∀ x : τ a, ((x ϵ A) ⇔ (x ϵ B))));

// ---- typed function application f(x) ---------------------------------------
// A relation r : τ(pow(prod a b)) applied as a function to x : τ a yields τ b.
// Uninterpreted (as the old `eapp : τ ι → τ ι → τ ι` is); the reconstruction
// supplies the domain/range codes a, b.  This is the Phase 4.C crux symbol.
constant symbol eapp [a b] : τ (pow (prod a b)) → τ a → τ b;
