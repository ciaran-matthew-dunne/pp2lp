// lemmas/Zmul.lp — the ℤ ring-multiplication laws the reflective coefficient
// normalizer (Reflect.lp) uses, under the names it uses them by.
//
// Stdlib >= 2.0.0 proves these laws itself (Stdlib.Z: *_assoc, *_com, *_neutral,
// *_distr_l, *_distr_r, *Z0), so this file only restates them; up to Stdlib
// 1.4.0 it had to derive them from the binary Pos/Z representation.
require open Stdlib.Pos Stdlib.Z;
// B.lp loads Stdlib.ExtraRules, and rewrite rules are global once loaded.
// Requiring it here too gives the one proof below the same normal forms whether
// this file is compiled on its own or as a dependency of a file that loaded
// B.lp first.
require Stdlib.ExtraRules;

opaque symbol zmul_assoc x y z : π ((x * y) * z = x * (y * z)) ≔ *_assoc x y z;

opaque symbol zmul_add_distr_r x y z : π ((x + y) * z = x * z + y * z) ≔
  *_distr_r x y z;

opaque symbol zmul_add_distr_l a x y : π (a * (x + y) = a * x + a * y) ≔
  *_distr_l a x y;

opaque symbol zmul_0_r c : π (c * Z0 = Z0) ≔ *Z0 c;

opaque symbol zmul_1_l x : π (Zpos H * x = x) ≔
begin assume x; rewrite (*_com (Zpos H) x); refine *_neutral x end;

opaque symbol zmul_neg1_l : Π x, π (Zneg H * x = — x) ≔
begin induction { reflexivity } { assume p; reflexivity } { assume p; reflexivity } end;
