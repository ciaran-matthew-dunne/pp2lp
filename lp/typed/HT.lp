// HT.lp — heterogeneous (telescope-indexed) tuples for the typed encoding
//   (MIGRATION.md 1.3).  Promotes lp/HTuple.lp onto the typed foundation.
//
// A tuple is indexed by a TELESCOPE (a snoc list of Set codes), so each slot has
// its own type — exactly what B's binder-merge over mixed-type binders needs.
// The split helpers carry their telescopes explicitly (htake [s] [t] v): HT
// (s ++ₛ t) does not reveal s, t to unification (cf. B.lp's take [n] [m]).
//
// This file: the foundation + the four n-ary quantifiers (!!h/??h/♢h/♡h) and
// their algebraic laws.  The ALL/NRM/XST RULE ports ride on Res (Prop-level,
// reused) and live in Phase 2.3/2.4.  HT η and the htake/hdrop projection-commute
// lemmas (which need code_at index-bound facts) are 1.3's remaining slice.
require open Stdlib.Nat Stdlib.Eq Stdlib.FOL Stdlib.PropExt pp2lp.typed.Codes;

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
symbol htake [s t] : HT (s ++ₛ t) → HT s;
rule htake [_]  [◇]       $v           ↪ $v
with htake [$s] [$t ⊙ _] (hcons $w _)  ↪ htake [$s] [$t] $w;

symbol hdrop [s t] : HT (s ++ₛ t) → HT t;
rule hdrop [_]  [◇]       _            ↪ hunit
with hdrop [$s] [$t ⊙ _] (hcons $w $y) ↪ hcons (hdrop [$s] [$t] $w) $y;

// Canonical inhabitant of HT s (every slot `el a`), for rules needing a witness
// of a vacuous binder (e.g. NRM1).  The HT analogue of B.lp's inh_tuple.
symbol hinh [s] : HT s;
rule hinh [◇]        ↪ hunit
with hinh [$s ⊙ $a]  ↪ hcons (hinh [$s]) (el $a);

// ===========================================================================
// n-ary quantifiers over HT  (rigid, mirroring B.lp's !! / ?? / ♢ / ♡)
// ===========================================================================

constant symbol !!h [s] : (HT s → Prop) → Prop;
notation !!h quantifier;
constant symbol pi_to_!!h [s] (P : HT s → Prop) : (Π v : HT s, π (P v)) → π (`!!h v, P v);
constant symbol !!h_to_pi [s] (P : HT s → Prop) : π (`!!h v, P v) → Π v : HT s, π (P v);

constant symbol ??h [s] : (HT s → Prop) → Prop;
notation ??h quantifier;
constant symbol pi_to_??h_intro [s] (P : HT s → Prop) : Π v : HT s, π (P v) → π (`??h v, P v);
constant symbol pi_to_??h_elim [s] (P : HT s → Prop) [R : Prop]
  : (Π v : HT s, π (P v) → π R) → π (`??h v, P v) → π R;

// ♢h (goal-side) / ♡h (hypothesis-side) universals — both !!h, proof-search role.
symbol ♢h [s] : (HT s → Prop) → Prop ≔ !!h;
notation ♢h quantifier;
constant symbol pi_to_♢h [s] (P : HT s → Prop) : (Π v : HT s, π (P v)) → π (`♢h v, P v);
constant symbol ♢h_to_pi [s] (P : HT s → Prop) : π (`♢h v, P v) → Π v : HT s, π (P v);

symbol ♡h [s] : (HT s → Prop) → Prop ≔ !!h;
notation ♡h quantifier;
constant symbol pi_to_♡h [s] (P : HT s → Prop) : (Π v : HT s, π (P v)) → π (`♡h v, P v);
constant symbol ♡h_to_pi [s] (P : HT s → Prop) : π (`♡h v, P v) → Π v : HT s, π (P v);

// ===========================================================================
// Quantifier algebra  (cf. lemmas/Tuple.lp — propExt + the bridges, no induction)
// ===========================================================================

// Pointwise equality lifts to !!h equality.
opaque symbol !!h_cong [s] [P R : HT s → Prop]
  : (Π v : HT s, π (P v = R v)) → π ((`!!h v, P v) = (`!!h v, R v)) ≔
begin
  assume s P R h;
  refine propExt _ _ _ _
  { assume hP; refine pi_to_!!h R (λ v, =⇒ (h v) (!!h_to_pi P hP v)) }
  { assume hR; refine pi_to_!!h P (λ v, =⇒ (eq_sym (h v)) (!!h_to_pi R hR v)) }
end;

// Pointwise equality lifts to ??h equality.
opaque symbol ??h_cong [s] [P R : HT s → Prop]
  : (Π v : HT s, π (P v = R v)) → π ((`??h v, P v) = (`??h v, R v)) ≔
begin
  assume s P R h;
  refine propExt _ _ _ _
  { assume hP; refine pi_to_??h_elim P (λ v hPv, pi_to_??h_intro R v (=⇒ (h v) hPv)) hP }
  { assume hR; refine pi_to_??h_elim R (λ v hRv, pi_to_??h_intro P v (=⇒ (eq_sym (h v)) hRv)) hR }
end;

// ♢h and ♡h equal !!h (from the bridges, via propExt).
opaque symbol ♢h_eq_!!h [s] (P : HT s → Prop) : π ((`♢h v, P v) = (`!!h v, P v)) ≔
begin
  assume s P;
  refine propExt _ _ _ _
  { assume h; refine pi_to_!!h P (♢h_to_pi P h) }
  { assume h; refine pi_to_♢h P (!!h_to_pi P h) }
end;

opaque symbol ♡h_eq_!!h [s] (P : HT s → Prop) : π ((`♡h v, P v) = (`!!h v, P v)) ≔
begin
  assume s P;
  refine propExt _ _ _ _
  { assume h; refine pi_to_!!h P (♡h_to_pi P h) }
  { assume h; refine pi_to_♡h P (!!h_to_pi P h) }
end;
