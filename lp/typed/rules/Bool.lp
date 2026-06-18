// Boolean rules (§A.15) — typed encoding, native 𝔹 (MIGRATION.md 2.6).
//
// BTRUE/BFALSE → Stdlib's true/false; `V : τ ι` → `V : τ bool` (= 𝔹); the
// `V ϵ BOOL` side-conditions VANISH (V : 𝔹 IS the typing, and bool_cases is now
// total over 𝔹).  bool_distinct / bool_cases come from BoolB (via the Prelude);
// the old btrue_in_bool / bfalse_in_bool membership lemmas have no counterpart.
//
// (Per the coverage note these BOOL rules are unreachable end-to-end — PP can't
// prove bool() round-trips under bare kinds, so no replay exercises them — but
// the family is ported for completeness.)
require open pp2lp.typed.rules.Res;

// ---- BOOL11/12: Context extension ----

opaque symbol BOOL11 [V : τ bool] [P : Prop]
  : (π (V = true) → π (¬ (V = false)) → π P)
  → π ((V = true) ⇒ P) ≔
begin
  assume V P h1 hvt;
  refine h1 hvt _;
  assume hvf;
  have h : π (true = false) { rewrite left hvt; refine hvf };
  refine bool_distinct h
end;

opaque symbol BOOL12 [V : τ bool] [P : Prop]
  : (π (V = false) → π (¬ (V = true)) → π P)
  → π ((V = false) ⇒ P) ≔
begin
  assume V P h1 hvf;
  refine h1 hvf _;
  assume hvt;
  have h : π (true = false) { rewrite left hvt; refine hvf };
  refine bool_distinct h
end;

// ---- BOOL21/22: Symmetry ----

opaque symbol BOOL21 [V : τ bool] [P : Prop]
  : π ((V = true) ⇒ P) → π ((true = V) ⇒ P) ≔
begin assume V P h1 h2; refine h1 (eq_sym h2) end;

opaque symbol BOOL22 [V : τ bool] [P : Prop]
  : π ((V = false) ⇒ P) → π ((false = V) ⇒ P) ≔
begin assume V P h1 h2; refine h1 (eq_sym h2) end;

// ---- BOOL31/32: Negation (bool_cases — now total, no ϵ BOOL) ----

opaque symbol BOOL31 [V : τ bool] [P : Prop]
  : π ((V = false) ⇒ P) → π (¬ (V = true) ⇒ P) ≔
begin
  assume V P h1 hnt;
  refine ∨ₑ (bool_cases V) _ _
  { assume hvt; refine ⊥ₑ (hnt hvt) }
  { assume hvf; refine h1 hvf }
end;

opaque symbol BOOL32 [V : τ bool] [P : Prop]
  : π ((V = true) ⇒ P) → π (¬ (V = false) ⇒ P) ≔
begin
  assume V P h1 hnt;
  refine ∨ₑ (bool_cases V) _ _
  { assume hvt; refine h1 hvt }
  { assume hvf; refine ⊥ₑ (hnt hvf) }
end;

// ---- BOOL41/42: Negation + symmetry ----

opaque symbol BOOL41 [V : τ bool] [P : Prop]
  : π ((V = false) ⇒ P) → π (¬ (true = V) ⇒ P) ≔
begin
  assume V P h1 hnt;
  refine ∨ₑ (bool_cases V) _ _
  { assume hvt; refine ⊥ₑ (hnt (eq_sym hvt)) }
  { assume hvf; refine h1 hvf }
end;

opaque symbol BOOL42 [V : τ bool] [P : Prop]
  : π ((V = true) ⇒ P) → π (¬ (false = V) ⇒ P) ≔
begin
  assume V P h1 hnt;
  refine ∨ₑ (bool_cases V) _ _
  { assume hvt; refine h1 hvt }
  { assume hvf; refine ⊥ₑ (hnt (eq_sym hvf)) }
end;

// ---- BOOL51/52: Absurd boolean equality (leaf rules) ----

opaque symbol BOOL51 [P : Prop]
  : π ((true = false) ⇒ P) ≔
begin assume P h; refine ⊥ₑ (bool_distinct h) end;

opaque symbol BOOL52 [P : Prop]
  : π ((false = true) ⇒ P) ≔
begin assume P h; refine ⊥ₑ (bool_distinct (eq_sym h)) end;

// ---- `_1` (Result-form) variants — §8.13 ----

// ¬(V=true) = (V=false) and ¬(V=false) = (V=true) (bool_cases + bool_distinct).
opaque symbol bool_not_true_eq_false [V : τ bool]
  : π ((¬ (V = true)) = (V = false)) ≔
begin
  assume V;
  refine propExt _ _ _ _
    { assume hnt; refine ∨ₑ (bool_cases V) (λ ht, ⊥ₑ (hnt ht)) (λ hf, hf) }
    { assume hf ht; refine bool_distinct (eq_trans (eq_sym ht) hf) }
end;

opaque symbol bool_not_false_eq_true [V : τ bool]
  : π ((¬ (V = false)) = (V = true)) ≔
begin
  assume V;
  refine propExt _ _ _ _
    { assume hnf; refine ∨ₑ (bool_cases V) (λ ht, ht) (λ hf, ⊥ₑ (hnf hf)) }
    { assume ht hf; refine bool_distinct (eq_trans (eq_sym ht) hf) }
end;

symbol BOOL11_1 [V : τ bool] [P : Prop] (h : π (V = true))
  (r : Res P) : Res ((V = true) ⇒ P)
  ≔ mk_1 (res_tm r) (eq_trans (imp_known_drop h) (res_eq r));

symbol BOOL12_1 [V : τ bool] [P : Prop] (h : π (V = false))
  (r : Res P) : Res ((V = false) ⇒ P)
  ≔ mk_1 (res_tm r) (eq_trans (imp_known_drop h) (res_eq r));

symbol BOOL21_1 [V : τ bool] [P : Prop]
  (r : Res ((V = true) ⇒ P)) : Res ((true = V) ⇒ P)
  ≔ mk_1 (res_tm r) (eq_trans (imp_cong_l (eq_comm_prop true V)) (res_eq r));

symbol BOOL22_1 [V : τ bool] [P : Prop]
  (r : Res ((V = false) ⇒ P)) : Res ((false = V) ⇒ P)
  ≔ mk_1 (res_tm r) (eq_trans (imp_cong_l (eq_comm_prop false V)) (res_eq r));

symbol BOOL31_1 [V : τ bool] [P : Prop]
  (r : Res ((V = false) ⇒ P)) : Res (¬ (V = true) ⇒ P)
  ≔ mk_1 (res_tm r) (eq_trans (imp_cong_l bool_not_true_eq_false) (res_eq r));

symbol BOOL32_1 [V : τ bool] [P : Prop]
  (r : Res ((V = true) ⇒ P)) : Res (¬ (V = false) ⇒ P)
  ≔ mk_1 (res_tm r) (eq_trans (imp_cong_l bool_not_false_eq_true) (res_eq r));

symbol BOOL41_1 [V : τ bool] [P : Prop]
  (r : Res ((V = false) ⇒ P)) : Res (¬ (true = V) ⇒ P)
  ≔ mk_1 (res_tm r)
       (eq_trans (imp_cong_l (eq_trans (not_cong (eq_comm_prop true V))
                                       bool_not_true_eq_false))
                 (res_eq r));

symbol BOOL42_1 [V : τ bool] [P : Prop]
  (r : Res ((V = true) ⇒ P)) : Res (¬ (false = V) ⇒ P)
  ≔ mk_1 (res_tm r)
       (eq_trans (imp_cong_l (eq_trans (not_cong (eq_comm_prop false V))
                                       bool_not_false_eq_true))
                 (res_eq r));

symbol BOOL51_1 [P : Prop] : Res ((true = false) ⇒ P)
  ≔ mk_0 (prop_eq_top BOOL51);
symbol BOOL52_1 [P : Prop] : Res ((false = true) ⇒ P)
  ≔ mk_0 (prop_eq_top BOOL52);
