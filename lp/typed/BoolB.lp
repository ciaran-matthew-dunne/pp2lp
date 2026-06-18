// BoolB.lp — native-𝔹 boolean foundation for the typed encoding
//   (MIGRATION.md 1.5).
//
// In the typed encoding a BOOL element IS a `τ bool` (Stdlib's 𝔹): there is NO
// from_bool/to_bool injection, NO `BOOL : τ ι` range, and NO `ϵ BOOL` membership
// predicate — `b : τ bool` IS the boolean typing.  The two facts the old bool
// rules built on (bool_distinct = constructor disjointness, bool_cases = case
// analysis) are Stdlib.Bool's directly; the old `BTRUE`/`BFALSE` become Stdlib's
// `true`/`false`, and the membership lemmas (btrue_in_bool, …) simply vanish.
//
// Aliased here under the old names so the Phase 2.6 BOOL rule ports read
// uniformly.  The BOOL rule family itself is Phase 2.6.
require open pp2lp.typed.Codes Stdlib.Eq Stdlib.FOL;

// bool(P): cast a predicate to a BOOL element.  Uninterpreted, as the old
// `bool_of : Prop → τ ι` is (proofs never compute on it).
constant symbol bool_of : Prop → τ bool;

// Constructor disjointness: true ≠ false (was a transported proof; now direct).
opaque symbol bool_distinct : π (true ≠ false) ≔ true≠false;

// Case analysis (was guarded by `ϵ BOOL`; now total over τ bool = 𝔹).
opaque symbol bool_cases (b : τ bool) : π ((b = true) ∨ (b = false)) ≔ case_𝔹 b;
