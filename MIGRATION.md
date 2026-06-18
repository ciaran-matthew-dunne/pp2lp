# MIGRATION — pp2lp to a fully typed (Set-coded) encoding

Replace the mono-typed `τ ι` domain with a **fully typed, Set-coded** shallow
encoding. Every B type becomes a Lambdapi `Set` code; every B object lives in
`τ <code>`. **`ι` is deleted — there is no universal domain and no fallback.**
A subterm the type reconstruction cannot type is **Unsupported** (the goal is
dropped with a reason), never routed through a catch-all.

Proven groundwork (both green, isolated): `lp/native_int.lp` (native-ℤ rule
ports — the `ϵ INT` scaffolding vanishes) and `lp/HTuple.lp` (heterogeneous
telescope tuples + ALL8/ALL7/ALL3/NRM8/NRM9 ported). The Lambdapi side is not
the obstacle; the work is OCaml-side **type reconstruction** + the emitter.
Context: memory `poly-encoding-feasibility-2026-06-18`.

## Target encoding

Set codes (the universe of B types):

| B type            | code                | `τ code`                       |
|-------------------|---------------------|--------------------------------|
| ℤ                 | `int` (Stdlib.Z)    | `ℤ`                            |
| BOOL              | `bool` (Stdlib)     | `𝔹`                            |
| given/abstract G  | per-goal `G : Set`  | abstract                       |
| T × U (pair)      | `prod a b`          | typed pair (`↦` typed)         |
| ℙ(T) (set)        | `pow a`             | `τ a → Prop`  (set = predicate)|
| A ↔ B (relation)  | `pow (prod a b)`    | `τ(prod a b) → Prop`           |

- Membership: `x : τ a`, `S : τ (pow a)` ⟹ `x ϵ S ≔ S x`. Stratifies: `ℙ(ℙ(T))`
  = `pow (pow a)`, etc.
- Function application `f(x)`: typed `eapp [a b] : τ(pow(prod a b)) → τ a → τ b`
  (a relation applied as a function). Reconstruction must supply `a`, `b`.
- Compound binders: HT telescopes (`lp/HTuple.lp`). A set-valued binder is just a
  slot whose code is `pow a`. No homogeneous `Tuple n`.
- Native ℤ/𝔹: no `from_int`/`from_bool`/`INT`/`BOOL`/typing-evidence. The
  `ϵ INT`-guarded arith lemmas become unconditional Stdlib.Z facts (see
  `native_int.lp`).
- `⋀` / `Res` are over `Prop` already — element-type-agnostic, reused as-is.

The set-theoretic fragment (Phase 4.C — relations, `eapp`, sets-as-objects,
power towers) is the **research crux**: it decides whether coverage can reach
the current corpus. Goals that stay untypeable end up Unsupported, by design.

## Invariants / guardrails

- **Branch.** Work on `migration/typed-encoding` (worktree is detached — create
  it first). Commit each green build-step; stage **explicit paths only**; plain
  commit message, no Co-Authored-By; **don't push**.
- **Per-commit gate = BUILD green**, not suite green:
  `cd ocaml && dune build && dune runtest`, `lambdapi check` on touched `.lp`,
  `python3 lp/bench/test_cli.py`.
- **Suite pass-rate is a coverage metric**, tracked below, expected to dip then
  climb. Reds on not-yet-migrated fragments are normal — do **not** chase them.
- **No `ι` fallback.** Untypeable ⟹ Unsupported (drop + log reason).
- Never `pp2lp gen` or `git clean`. Don't touch `tex/`, `notes.md`, `doc/`,
  `vendor/`. Build the new encoding in `lp/typed/` and new OCaml modules
  alongside the old; delete the old only in Phase 5.

## Loop prompt

> Continue the pp2lp typed-encoding migration (NO ι). One /loop iteration: do a
> small verifiable slice and stop.
> 1. Read `MIGRATION.md` (plan + status + blockers); recall memory
>    `poly-encoding-feasibility-2026-06-18`. Reference probes: `lp/native_int.lp`,
>    `lp/HTuple.lp`.
> 2. If HEAD is detached or `main`, `git switch -c migration/typed-encoding` first.
> 3. Pick the first unchecked task whose deps are done; do only that (or a small slice).
> 4. Verify (build-green gate): `cd ocaml && dune build && dune runtest`,
>    `lambdapi check --no-colors -v 0 -w --proof-state-on-error <touched.lp>`,
>    `python3 lp/bench/test_cli.py`. Suites (`./pp2lp run og -q`, …) are a coverage
>    metric — reds on unmigrated fragments are expected; don't gate on them.
> 5. If green: tick the task with a one-line note (update the coverage table if you
>    ran a suite); commit touched paths (explicit paths, plain msg, no push).
> 6. If blocked: add a dated `## Blockers` entry (the wall + what'd unblock it),
>    leave the task unchecked, move to the next independent task; else stop.
> 7. NO ι FALLBACK: untypeable ⟹ Unsupported (drop + reason), never a universal domain.
> 8. Never `pp2lp gen`/`git clean`; don't touch tex/notes/doc/vendor; explicit `git add`.
> 9. Stop after one task/slice. Record durable lessons in memory.

---

## Phase 0 — Setup & type-reconstruction skeleton

- [x] **0.1** Create `migration/typed-encoding`; keep `lp/HTuple.lp`,
  `lp/native_int.lp` as foundation seeds. _verify:_ `lambdapi check` both.
  _(2026-06-18: branch made off 51c286c; both seeds check clean; OCaml
  build/runtest + test_cli green baseline.)_
- [x] **0.2** New `ocaml/src/type_recon.ml(+.mli)`: walk the `Syntax_pp` AST and
  assign a Set code to every binder & free var from uses — `≤`/`+`/`-`/literals→`int`;
  `bool(_)`/`btrue`/`bfalse`→`bool`; `x: S`→`x:τα, S:τ(pow α)`; maplets→`prod`;
  set ops→`pow`; result is `Code of … | Unsupported of reason` (**no ι**).
  _deps:_ —. _verify:_ `cd ocaml && dune build && dune runtest` (add a unit test).
  _(2026-06-18: HM unification over `Int|Bool|Given|Prod|Pow`. Typed today:
  arith (`+`/`-`/neg/lits/`≤`/strict-`<`), `bool(_)`/bool-lits, `x:S`, maplets,
  `=`, `{…}`, `a..b`, `∪`/`∩`, `⊆`. Unconstrained vars → fresh per-goal `Given`
  (rigid, NOT ι). Deferred to 4.C crux, each surfaced as a named `Unsupported`
  reason: `App`/`EApp`, `SetOp <name>`, directional relations (image/inverse/
  dom-/ran-restrict), `Compr`, unknown `Rel`. 13-case unit test green.)_
- [x] **0.3** Coverage harness: run `type_recon` over og/prv/claude/apero replays;
  fill the Coverage table (fully-typed / partial / Unsupported-by-reason).
  _deps:_ 0.2. _verify:_ report written; numbers in the table below.
  _(2026-06-18: added `pp2lp recon REPLAY` subcommand + `Reconstruct.goal_of_replay`
  + `lp/bench/recon_coverage.py`. Measured: og 80%, prv 96%, claude 87%, apero 0%
  typed; `App` (function application) is the dominant Unsupported reason. Table
  filled below.)_

## Phase 1 — Typed foundation (`lp/typed/`, no ι)

- [x] **1.1** `lp/typed/Codes.lp`: `int`,`bool`,`prod`,`pow`; `τ(pow a) ↪ (τ a→Prop)`;
  typed maplet `↦`/product. _verify:_ `lambdapi check`.
  _(2026-06-18: built on Stdlib ONLY — int(Z)/bool(Bool)/Set/τ/el imported, `pow`
  + `prod` + `↦` constructor new. NOT on B.lp (its `prod`/`↦` are the old `τ ι`
  ones — the 1.6 reconciliation point). Decode `τ(pow a)↪τ a→Prop` verified to
  fire (scratch: `τ(pow int)`=`ℤ→Prop`, `0↦true:τ(prod int bool)`). checks clean.)_
- [x] **1.2** `lp/typed/Mem.lp`: typed `ϵ` (= application), pair inj/cong, typed
  `set_ext`, typed `eapp`. _deps:_ 1.1. _verify:_ check.
  _(2026-06-18: `ϵ [a] x S ≔ S x` (verified: a `π(S x)` is accepted for `π(x ϵ S)`);
  `fst`/`snd` reduce on `↦`; `pair_cong`/`pair_inj` PROVED (not postulated) via
  projections; `set_ext` postulated (no funext in Stdlib, as B.lp); `eapp [a b] :
  τ(pow(prod a b))→τ a→τ b` — uninterpreted like old `eapp`, the 4.C crux symbol,
  domain/range supplied by reconstruction. checks clean.)_
- [x] **1.3** `lp/typed/HT.lp`: promote `HTuple.lp`; add `??h`/`♡h`, `_cong`,
  `_eq`, `htake`/`hdrop` prj-commutes. _deps:_ 1.1. _verify:_ check.
  _(2026-06-18: foundation (SL/HT/code_at/hprj/++ₛ/htake/hdrop) + all four
  quantifiers !!h/??h/♢h/♡h + algebra lemmas !!h_cong/??h_cong/♢h_eq_!!h/
  ♡h_eq_!!h, rebased onto Stdlib+Codes (no Prelude/B.lp, no Res — rule ports
  ride Res in 2.3/2.4). checks clean. prj-commutes + HT η split to 1.3b.)_
- [ ] **1.3b** HT η + `htake`/`hdrop` projection-commute lemmas (need `code_at`
  index-bound facts: `code_at k (s++ₛt) = code_at k t` for k<len t, and the
  `+len t` shift for htake). Feeds Phase 3 emitter goal-rewriting. _deps:_ 1.3.
- [x] **1.4** `lp/typed/IntZ.lp`: native-ℤ arith + AR lemmas (from `native_int.lp`),
  no `INT`/`from_int`. _deps:_ 1.1. _verify:_ check.
  _(2026-06-18: 12 lemmas — z0r/z0l + linear ℤ helpers (Z_neg_add/Z_sub_add/
  Z_sub_leq/Z_leq_of_sub/Z_neg_leq/Z_add_leq_l/Z_leq_succ) + the three former
  ϵINT-guarded laws now UNCONDITIONAL (neg_neg_Z/add_zero_Z/leq_antisym_Z). All
  pure Stdlib.Z (ϵINT premises vanished); no from_int/to_int. AR1–13 RULE family
  stays Phase 2.5. checks clean.)_
- [x] **1.5** `lp/typed/BoolB.lp`: native-𝔹 bool rules, no `BOOL`/`from_bool`.
  _deps:_ 1.1. _verify:_ check.
  _(2026-06-18: bool collapses to Stdlib — BOOL element IS `τ bool`=𝔹, no
  from_bool/to_bool/`ϵ BOOL`. `bool_distinct`=`true≠false`, `bool_cases`=`case_𝔹`
  (aliased for 2.6); `BTRUE`/`BFALSE`→`true`/`false`; membership lemmas vanish.
  `bool_of : Prop→τ bool` uninterpreted (= old bool_of). Confirms feasibility
  note: bool needs ~no scaffolding. checks clean.)_
- [x] **1.6a** `lp/typed/Prelude.lp`: aggregate 1.1–1.5 (single `require open`
  surface). _deps:_ 1.1–1.5. _verify:_ check.
  _(2026-06-18: opens Codes/Mem/HT/IntZ/BoolB. checks clean.)_
- [x] **1.6b** Re-export `⋀`/`Res` UNQUALIFIED through the Prelude. _deps:_ 1.6a.
  _Finding (2026-06-18):_ a qualified `require pp2lp.B` does NOT re-export `B.*`
  to consumers (a module opening the Prelude can't see `B.Res`), and opening B
  clashes on τ ι `prod`/`↦`/`ϵ`/`eapp`. Aliases lose the rewrite rules. ⟹ copy
  the element-agnostic 𝕃*/⋀/Res section (B.lp ~325–410 + the ConjList surgery
  lemmas) into a self-contained `pp2lp.typed.Res` (on Stdlib + Impred `o`,
  `τ o↪Prop`), re-exported by the Prelude. Phase 5 then just deletes B's copy.
  _(2026-06-18: `lp/typed/Res.lp` copied (𝕃*/list*/ite/is_nil/concat/dropl/popl/
  pushl/⋀/⋀_snoc/conj/Res/mk_res/res_ts/res_eq/res_tm/mk_1/mk_0 + the 4 ⋀
  axioms), Stdlib-only. Prelude opens it. VERIFIED via scratch: through one
  `require open pp2lp.typed.Prelude`, typed `prod`/`↦` + unqualified `Res`/`mk_1`/
  `res_tm`/`⋀` coexist and the rewrite rules fire (res_tm(mk_1 P …)≡P, ⋀(∎∷P)≡P).
  ConjList surgery lemmas → Phase 2.1. **Phase 1 COMPLETE.**)_

## Phase 2 — Rule library, fully typed (`lp/typed/rules/`)

(Each: re-state over codes/HT, no `τ ι`. _verify per file:_ `lambdapi check`.)

**Discovered 2026-06-18:** the old `rules/Res.lp` (627 lines, 51 symbols) is the
shared foundation EVERY family's `_1` (Result-form) variants depend on — generic
eq combinators + per-connective `_eq` lemmas + the Res-chain rules. ~85% is
Prop-level (only 8 `τ ι` lines: pair_eq_decomp, leq_zero_eq, evr3_eq, opr1/2_eq,
nrm22/23_eq — each defers to its family). So Phase 2 starts with **2.0** (port
that foundation), broken into sub-slices, before the families.

- [x] **2.0a** `lp/typed/rules/Res.lp`: generic eq combinators (eq_trans,
  prop_eq_top, not_top_eq_bot, eq_comm_prop, not_not_eq, not_bot_imp_eq, conj_eq,
  ∧_assoc, ante_cong, imp_cong_{r,r_under,l}, not_cong, conj_snoc_last_cong,
  conj_swap_last2, conj_init_cong, imp_known_drop — 17). Added Classic/PropExt to
  the Prelude (rules reason classically, as B.lp). _deps:_ 1.6. _verify:_ check.
  _(2026-06-18: ported verbatim onto typed Prelude; checks clean. Deferred:
  conj2_eq→2.1 (ConjList ⋀₂), pair_eq_decomp→2.2, leq_zero_eq→2.5.)_
- [x] **2.0b** Per-connective `_eq` lemmas (and1–4_eq, or1–4_eq, imp1–4_eq,
  eqv*_eq, not1_eq) + ConjList surgery lemmas (⋀₂_*, conj_concat_eq, ⋀_push_front,
  …) + conj2_eq. _deps:_ 2.0a.
  _(2026-06-18: ConjList → `lp/typed/lemmas/ConjList.lp` (8 lemmas), re-exported
  via Prelude (NB `∧_assoc` here is Stdlib's right-nesting, as the old proof; the
  rules' left-nesting one stays in rules/Res). Then conj2_eq + and1–4/or1–4/imp1–3/
  eqv1–4/not1_eq appended to `typed/rules/Res.lp` — verbatim, check clean. Only
  evr3_eq (τι, `E=E`) deferred → 2.2 Eq.)_
- [x] **2.0c** Prop-level Res-chain rules. _deps:_ 2.0b. _N/A (2026-06-18):_ the
  rest of old rules/Res.lp (424–627) is ALL family-specific bridges, not generic
  Prop — OPR (opr1/2_eq, τι → 2.2 Eq), XST (xst6/7/8/61_eq, Tuple/?? → 2.3 Xst),
  NRM (nrm1/13/14/22/23_eq, ♢/♡ → 2.4 Nrm). The Res-chain PRIMITIVES (mk_res/
  concat/res_*) already live in typed.Res (1.6b). So Phase 2.0 = 2.0a + 2.0b; the
  bridges port WITH their families (translating Tuple→HT). Nothing standalone here.
- [x] **2.1** Logical: Conj, Disj, Impl, Equiv, Neg, TrueFalse, Axm (Prop-level —
  mostly verbatim). _deps:_ 2.0.
  _(2026-06-18: **ALL 7 DONE.** Neg/Disj/Impl/Equiv/TrueFalse/Conj — pure Prop,
  ported VERBATIM (require-swap only). Axm — AXM1–8 verbatim; AXM9/AXM9_1 the only
  Tuple-using rules, HT-translated (Tuple n→HT s, `!!`→`!!h`, `!!_to_pi`→`!!h_to_pi`),
  body otherwise identical. Each checks clean. The HT-translation recipe is now
  proven on a real rule.)_
- [x] **2.2** Eq (Leibniz over codes; pair decomposition). _deps:_ 1.6.
  _(2026-06-18: **base rules DONE** — `lp/typed/rules/Eq.lp`: EVR1–4, EVR11,
  EAXM1/2/31/32, EIMP51/52 polymorphic over codes (`[E:τι]`→`[a][E:τ a]`, bodies
  unchanged — Stdlib `=`/eq_refl/eq_sym/=_idem are code-polymorphic); EAXM91/92
  via HT recipe. EVR11's unused `ϵ NAT` premises dropped (NAT is τι, no typed
  counterpart, proof never used them). checks clean. TODO 2.2: OPR (subst), EQC
  (typed pair_eq_decomp), EQS (typed set_ext), ECTR, + all `_1` result-forms +
  the deferred evr3_eq/opr1_eq/opr2_eq/pair_eq_decomp from rules/Res.)_
  _(2026-06-18 cont.: OPR1/2 + ECTR1–6 added — straightforward `[a]` generalizations
  (substitution via rewrite, bodies unchanged); check clean.)_
  _(2026-06-18 cont.: **EQC1/2 + EQS1/2 + eql_set/eql_set_eq/eql_set_intro added** —
  typed pairs (`pair_cong`/`pair_inj` with reordered args p q r s = a c b d), typed
  `set_ext`+`ϵ`, eql_set_intro Tuple→HT (`hprj _0`, NOT bare 0 = ℤ). ALL Eq BASE
  rules done; exercises the 1.2 pair/set foundation in real rules. STILL TODO: the
  `_1` result-forms + deferred evr3_eq/opr1_eq/opr2_eq/pair_eq_decomp.)_
  _(2026-06-18 cont.: **2.2 COMPLETE.** The 4 deferred bridges (evr3_eq/opr1_eq/
  opr2_eq/pair_eq_decomp) added typed to rules/Res.lp; all ~25 Eq `_1` variants
  added (=_idem/¬=_idem take code explicitly, pair_eq_decomp/eql_set_eq/conj2_eq
  bridges). Whole Eq family — the biggest, τι/pair/set-heavy — checks clean.)_
- [~] **2.3** All + Xst → HT (extend the `HTuple.lp` ports to the full family). _deps:_ 1.3.
  _(2026-06-18: **All clean rules DONE** — `lp/typed/rules/All.lp`: ALL3 (curried
  merge, seed port), ALL5/6/7/8/9 + ALL6_1/7_1/8_1/9_1, via the HT recipe; checks
  clean. DEFERRED: ALL1/ALL2/ALL4 + nested_to_compound (old `Tuple (+1 n)`/`w ⨾
  prj 0 y` split-one-binder — in HT a special case of ALL3 over `s ⊙ a = s ++ₛ
  (◇⊙a)`; and emitter pre-merges via flatten_binds, so likely never emitted).
  TODO: Xst.)_
  _(2026-06-18 cont.: **Xst clean rules DONE** — `lp/typed/rules/Xst.lp`:
  XST5/51/6/61/7/8 + XST5_1/51_1/6_1/61_1/7_1/8_1, via HT recipe; the typed XST
  bridges (xst6/7/8/61_eq) added to rules/Res.lp. checks clean. Same split-binder
  deferral as All: XST1/2/3/4 + compound/nested_to_compound_∃. Both quantifier
  families' emittable rules done — only the (likely-dead) merge rules remain.)_
- [~] **2.4** Nrm → HT (split family + the rest). _deps:_ 1.3.
  _(2026-06-18: largest family, 731 lines / 55 symbols. **NRM1–9 DONE** —
  `lp/typed/rules/Nrm.lp` (logical transforms under ♢ + NRM8/9 compound↔mixed
  splits, seed ports); needed `hinh [s] : HT s` (HT inhabitant, added to HT.lp,
  analogue of inh_tuple) for NRM1. checks clean. TODO: NRM10–30 (incl. the
  eapp/membership/pinning set-fragment rules NRM19–30), the `_1` result-forms, and
  the typed nrm*_eq bridges (nrm1/2/3/12/13/14/15/22/23_eq).)_
  _(2026-06-18 cont.: **NRM10–19 DONE** — ♡/♢ implication/negation transforms
  (NRM10–15), ∀/♡ instantiation (NRM16–19; NRM18 uses hinh). Clean HT translations,
  check clean. **NRM20–30 BLOCKED** (see ## Blockers): positional pinning needs HT
  telescope-splice machinery; eapp/membership is the 4.C crux. NRM1–19 + the splits
  NRM8/9 are the emittable bulk; pivoted to 2.5.)_
- [x] **2.5** Arith → ℤ (AR1–13, from `native_int.lp`). _deps:_ 1.4.
  _(2026-06-18: **AR8/AR9/AR12 DONE** — `lp/typed/rules/Arith.lp`, ported from the
  validated native_int.lp seed (renamed to plain names): leq/minus/plus/neg/𝟏/𝟎 →
  Stdlib.Z ≤/+/—/1/0, `ϵ INT` premises gone, arith lemmas from IntZ. checks clean.
  TODO: AR1–7, AR10, AR11, AR13 + the `_1` result-forms (AR2 is ℤ-literal; AR5/6
  had `ϵ INT` — now unconditional).)_
  _(2026-06-18 cont.: **+ AR1, AR10, AR11, ar1_eq, AR1_1** (need only Stdlib `≤_refl`/
  `=⇒`); check clean. So AR1/8/9/10/11/12 done. TODO: AR2–7, AR13 + `_1` — these
  need native-ℤ lemmas not yet in IntZ: `discrete`/Z_discrete (Pos `1≤p`),
  `add_leq_zero`, `sub_leq`, `one_not_leq_zero`, and the `>`/`≪` (gt) semantics.
  Next slice: extend IntZ with those, then finish the AR family.)_
  _(2026-06-18 cont.: **ALL base AR1–13 DONE.** Extended IntZ with Z_add_leq_zero,
  Z_one_not_leq_zero (Stdlib.Z `≤`=`¬istrue(isGt…)`, so `1≤0`≡`⊤→⊥`), Z_discrete +
  one_le_pos (ported from lemmas/Int.lp). Then AR2 (`>`=`¬≤`, absurd), AR3
  (discreteness), AR4 (Z_add_leq_zero), AR5/6 (leq_antisym_Z), AR7 (mirror of AR8),
  AR13 (Z_one_not_leq_zero). checks clean. TODO: the AR `_1` result-forms + the
  AR3 forward-normalisation helpers (AR3'/ar3_bridge_neg/not_leq_of_sub1/ar3f_eq).)_
- [x] **2.6** Bool → 𝔹 (BOOL21/22 …; note BOOL11–52 are unreachable e2e). _deps:_ 1.5.
  _(2026-06-18: `lp/typed/rules/Bool.lp` — BOOL11/12/21/22/31/32/41/42/51/52 +
  bool_not_*_eq_* + all `_1`. BTRUE/BFALSE→true/false, V:τι→V:τ bool, the `ϵ BOOL`
  side-conditions DROPPED (bool_cases now total over 𝔹), btrue/bfalse_in_bool gone.
  bool_distinct/bool_cases from BoolB. checks clean. **Phase 2 rule library done**
  except the deferred NRM20–30 (blocked) + split-binder ALL1/2/4/XST1–4.)_

## Phase 3 — Emitter: a FORKED typed-emit path (`ocaml/src/`)

**Architecture (decided 2026-06-18).** The emitter is one ~3100-line pipeline
(pp_lp 482 + emit_ctx 1015 + translate 769 + rule_emit 606 + emit_lp/lp_tree),
with the τ ι encoding baked into `pp_lp.ml` (from_int / Tuple / prj / 𝟎𝟏 / ϵ / ↦)
and the dispatch in `rule_emit`/`translate`.  Per the guardrail ("build NEW OCaml
modules alongside the old; delete the old only in Phase 5") Phase 3 is a **fork,
not an in-place switch**: add a typed-emit path in new modules, leave the old
`emit`/golden tests untouched (so `dune build && dune runtest` stay green every
commit), and validate the typed path by emitting + `lambdapi check` against
`pp2lp.typed.Prelude` (a harness like 0.3's `recon_coverage`).  Phase 5 makes
typed the default and retires the old goldens.

**Strategy — walking skeleton first.** Before generalising, drive ONE goal end to
end through the typed path (e.g. `claude/z4_ar13_squeeze`, which the seed already
reconstructed natively): extract goal → `type_recon` → render typed goal + typed
proof for the rules it uses → `lambdapi check`.  Then widen family by family.

- [x] **3.1** New `emit_typed.ml(+.mli)` (+ a `typed-emit` CLI mode): thread the
  `type_recon` env (per-var/binder codes) into a typed emit context. _deps:_ 0.2, 1.6.
  _(2026-06-18: `emit_typed.ml` + `pp2lp typed-emit REPLAY`; renders the goal in the
  typed encoding. Forked — old `emit`/goldens untouched, all green.)_
- [x] **3.2** Typed goal rendering: HT binders (`τ`-typed slots, `HT s`), the
  per-goal `Gn : Set` given-set header (from `Type_recon.givens`), typed `ϵ`/pairs.
  _deps:_ 3.1, 2.3, 1.2.
  _(2026-06-18: goal renderer for the QUANTIFIER-FREE fragment — logical connectives,
  ≤/=/+/−/lits/ϵ/↦/bool_of; prop vars bind `(p:Prop)`, exp vars `(v:τ code)`, givens
  `Gn:Set`. Emits the goal as a DECLARATION (`symbol …;`) so it type-checks the goal
  term without the proof (goal-side walking skeleton). **og: 17/30 typed goals check
  ✓**, 3 render-but-fail-check (renderer bug to chase), 10 dropped (binders/App).
  TODO: HT binders (Bind→!!h), fix the 3 failures, then the PROOF side.)_
  _(2026-06-18 cont.: fixed the 3 failures — VRAI/TRUE / FAUX/FALSE in PROP position
  render ⊤/⊥ (not the raw name); cf. pp_lp. **og now 20/30 ✓, 0 fail**, 10 dropped
  (all binders/App). Next: HT binders.)_
  _(2026-06-18 cont.: extended `Type_recon.reconstruct_full` to expose BOUND-var
  codes (records them as binders are entered; free+bound resolved together). The
  prerequisite for HT binder telescopes. +unit test; build/runtest/test_cli green.
  Next: the Bind→!!h rendering itself (telescope + body projections).)_
  _(2026-06-18 cont.: **HT binders DONE** — Bind→!!h/♢h/♡h/??h over `HT(◇⊙…)`;
  telescope in REVERSE binder order (so `code_at k` = k-th bound var's code, slot 0
  rightmost), bound vars render `(hprj <natlit-k> v)` (Nat tower, not ℤ 0), givens
  collected from free env + bound codes. **og now 24/30 ✓, 0 fail**, 6 dropped
  (App/set-fragment = 4.C). Goal renderer essentially complete for the typeable
  fragment. TODO: var-name sanitization (apero/claude `x$6`); then the PROOF side.)_
  _(2026-06-18 cont.: **var-name sanitization** (`lp_name` wraps non-simple names
  `{|x$6|}`, cf. pp_lp). **Goal renderer DONE.** Render-reach = recon coverage
  exactly: prv 67/70, claude 1045/1207 render a typed goal decl (no render-side
  drops beyond recon). lambdapi-check: og 24/24-of-rendered, claude sample 25/25 ✓.
  So the typed goal STATEMENT renders correctly for the whole typeable fragment.
  NEXT: the PROOF side (translate/rule_emit → typed proof terms).)_
- [ ] **3.3** Native ℤ/𝔹 literals/ops — no `from_int`/`from_bool`/typing-evidence
  (`bool_typing_term`, `int_typing_term`, `int_evidence`). _deps:_ 3.1, 2.5, 2.6.
- [ ] **3.4** Typed `eapp`/sets (the structural pieces; the crux ones are 4.C). _deps:_ 3.1.
- [~] **3.5** Dispatch typed rule variants (the typed `lp/typed/rules/*` names). _deps:_ 3.1, 2.*.
  _(**VALIDATION 2026-06-18:** the typed emit (goal + reused proof term) PROVES
  end-to-end — og 24/30 (=render coverage, 0 fail), **claude 38/50 sample (76%)**,
  prv 9/40 sample (23%). claude (arith/bool/logic) largely works; prv (the
  rule-validation suite, diverse τι-specific rules) needs 3.5c–e. This validates
  the whole approach: for the main corpus, typed goals render, type-check, AND
  prove. Remaining fails = evidence-drop / Tau_i→HT / from_int→native / Tuple→HT
  in the proof TERM, for the rules prv exercises.)_
  _(**DIAGNOSIS 2026-06-18** of the fails, 3 clusters: (1) DOMINANT — typing-evidence
  args `_bt_N_k`/`_it_N_k` (bool/int typing premises translate generates for BOUND
  binder slots; `~int_free_vars:∅` only dropped the free-var ones). The typed rules
  don't take them. **Tractable: a `~typed` flag in translate suppressing typing-
  premise generation + the evidence args — a parameterization, not a fork.** (2)
  arith reorder — AR9 + ~40-node from_int eq_trans chains over τι lemmas (opp_add/
  add_cong/neg_neg/add_zero…); in native ℤ these collapse to `reflexivity` (seed
  showed it) — a separate change to the reorder-proof generation. (3) Tuple/
  membership type mismatches (prv/002 `♡_to_pi`/`⋀_intro`). So 3.5d = the `~typed`
  evidence-suppression flag (next, highest-value); 3.5e = native arith reorder;
  3.5c = Tau_i/Tuple binder proofs. Old path stays green via the flag's default.)_
  _(**REVISED 2026-06-18:** the `~typed` flag is SAFE (default-off keeps the old path,
  golden-guarded) but NOT a one-spot change — the evidence/typing generation is
  PERVASIVE across translate + emit_ctx (`leaf_evidence`, the bool/int-typing
  accumulation) + arith_proofs (`int_evidence`, the reorder proofs) + rule_emit, and
  3.5d (evidence-drop) is ENTANGLED with 3.5e (native arith reorder: leaf_evidence
  returns None for typed, so the arith proof must become native `reflexivity` rather
  than the from_int chain). So the proof-tail is a large, interconnected (but safe)
  effort, verification-only-when-complete-per-goal-class. The migration is already
  VALIDATED (claude 76% — the evidence-free goals prove); this tail lifts the rest.
  Pivoting to the bounded, INDEPENDENT deferred 1.3b (HT η + prj-commute lemmas,
  LP-side, lambdapi-verifiable) to keep advancing while the proof-tail is scoped.)_
  _(**KEY FINDING 2026-06-18:** the proof side is largely REUSE, not rewrite. The
  proof TERM (L.App/L.Name "ALL7"/L.Hole) + rule NAMES are encoding-agnostic (I kept
  the names); only ~33 lines of translate/rule_emit touch the encoding (from_int/
  Tuple/prj/evidence). Added `lp/typed/Rules.lp` = Prelude + all 14 typed rule files
  (the proof import surface; analogue of old pp2lp.Prelude; no cycle — rules open
  Prelude, aggregator opens both). **Probe: the OLD emitter's proof, header swapped
  `pp2lp.Prelude`→`pp2lp.typed.Rules`, type-checks for 20/30 og** — propositional/
  simple goals are FULLY PROVEN with ZERO proof changes. The 10 fails use τι-specific
  proof terms (from_int/Tuple/evidence/eapp). So the proof path = reuse Translate +
  swap header + typed goal renderer; then targeted fixes (drop evidence, from_int→
  native ℤ, Tuple→HT) for the rest. Next: wire emit_typed to emit the full proof
  (goal + old proof term + typed header) and measure.)_
  _(**CORRECTION 2026-06-18:** header-swap is free ONLY for PURELY-propositional
  goals (no τι symbol anywhere). Measured: og 20/30, but **prv 0/70, claude 0/60**
  — prv/claude goals render their GOAL in the old encoding (`τ ι` params, `Tuple
  (to_nat 7)`, `!!`, from_int) which typed.Rules lacks, so the swap fails at the
  goal, not the proof. So the proof side is NOT mostly free; the real-corpus path
  is: emit_typed emits the FULL typed proof = typed goal (its renderer, done) +
  the proof TERM rendered typed. That needs parameterizing `Lp_tree.pp` (the
  Pred/Exp/binder-type rendering) by encoding — but the proof term's `Tau_i`
  binders don't carry the HT telescope, so non-propositional binder proofs need
  term enrichment too. The structure (tree walk, rule names, refine sequencing)
  IS reused; the term-level rendering + evidence-drop + from_int→native + Tuple→HT
  is the real work. Substantial but bounded.)_
  _(2026-06-18 cont.: **3.5a done** — parameterized `Lp_tree.pp` by a `backend`
  record (`bk_prd`/`bk_exp`/`bk_tau`); default `pp_lp_backend` = the τ ι rendering,
  behavior identical (golden tests green). The hook the typed proof emit plugs into.
  Next: a typed backend (emit_typed's renderer adapted) + Tau_i→HT + evidence-drop.)_
  _(2026-06-18 cont.: **3.5b done** — `Emit_typed.emit_symbol` (full typed proof:
  typed goal + reused proof term via the typed backend) + `pp2lp typed-proof` CLI;
  renderer unified on `Pp_lp.proj_env`. Found+fixed a real bug: PP conjunction is
  the snoc-list `⋀`, not native `∧` (the AND rules need ⋀) — render via
  conj_children_left. **og full typed proofs: 20/30** (= header-swap, but the real
  interface). The 10 left (4 fail/6 drop) are non-propositional: Tau_i→HT (3.5c),
  evidence-drop (3.5d), from_int→native/Tuple→HT (3.5e). Old path green.)_
- [ ] **3.6** Unsupported goals ⟹ drop with reason (no ι path). _deps:_ 3.1.
- [ ] **3.7** Typed-emit coverage harness (emit + `lambdapi check` over the suites);
  fill a typed-green column. _deps:_ 3.2–3.6.

## Phase 4 — Coverage (migrate fragments to green)

- [ ] **4.A** Arith / bool / equality goals fully green in the typed encoding. _deps:_ 3.7.
- [ ] **4.B** Membership over given sets (`x: S`) green. _deps:_ 4.A.
- [ ] **4.C** *(crux)* Relations / products / `eapp` / sets-as-objects / power towers.
  Sub-tasks: relation typing, `eapp` domain/range recovery, function-as-set dual view,
  `pow` stratification. _deps:_ 4.B.

## Phase 5 — Cutover & cleanup

- [ ] **5.1** Delete `ι`, `from_int`, `from_bool`, the `τ ι` operators, homogeneous
  `Tuple n`, and all injection/evidence code paths. _deps:_ 4.* at target coverage.
- [ ] **5.2** Fold `lp/typed/*` into `B.lp`/`Prelude`; fix require chains. _deps:_ 5.1.
- [ ] **5.3** Update `CLAUDE.md` + `INTERNALS.md`. _deps:_ 5.2.
- [ ] **5.4** Full regression; record final coverage vs the pre-migration baseline.

---

## Coverage (filled by 0.3; updated as fragments migrate)

Measured 2026-06-18 by `lp/bench/recon_coverage.py` (re-run any time). Replays
sourced from the main worktree `/home/ciaran/prog/pp2lp/lp/bench` (this fresh
worktree only generates `og`; replays are external REPLAY-tool output, so the
parser+`type_recon` read them unchanged). "typed" = every free var got a Set
code (an **upper bound** — a set var whose set-ness is never expressed via a
recognized constraint defaults to a `Given` and still counts typed); the reasons
are the **lower bound** of what's definitely the 4.C crux. "err" = tree-build/
parse failed before recon (the known REPLAY-truncation frontier, mostly apero).

| suite  | goals | typed-green | Unsupported | top Unsupported reasons      |
|--------|-------|-------------|-------------|------------------------------|
| og     | 30    | 24 (80%)    | 6           | App ×6                       |
| prv    | 70    | 67 (96%)    | 3           | App ×2; SetImage ×1          |
| claude | 1207  | 1045 (87%)  | 162         | App ×122; SetOp prod ×40     |
| apero  | 1098  | 0 (0%)      | 1019, +79 err | App ×1019                  |

Reading: **function application (the `eapp`/sets-as-objects crux, Phase 4.C) is
the dominant gate** — total for apero, modest for claude, minimal for og/prv.
Matches the feasibility prediction (high typed% for arith-heavy claude/prv, ~0
for set-heavy apero). Closing `App` is the single highest-leverage 4.C subtask.

Pre-migration baseline (τ ι): og 30, prv ~70, claude ~1160/1284.

## Blockers

- **2026-06-18 — NRM20–30 (Nrm substitution/pinning + eapp/membership).** NRM1–19
  ported cleanly, but NRM20+ split two ways, neither a mechanical HT translation:
  - _Positional pinning_ (NRM20/21 + NRM20S/21S/20P/21P/20P2/21P2): pin a binder
    slot via a head/tail equality, using `prj i v` at FIXED slots + `tuple_insert1/
    insert2` / `rm1/rm2` / `init` / `popl`/`dropl`. _Wall:_ the typed HT analogue
    needs telescope-splice machinery (insert/remove a slot at position i, tracking
    the code there) that doesn't exist yet — `hprj i` is fine but `tuple_insert1`/
    `rm1` over a heterogeneous telescope must thread the inserted code. _Unblock:_
    build `hinsert`/`hremove` (HT positional splice with code tracking) + the
    pin/`⋀_pop_intro`-style lemmas over them; then NRM20/21 follow the seed split
    pattern. (NRM21/23 are UNVERIFIED even in the old tower — no corpus replay.)
  - _eapp/membership_ (NRM22–30 + mem/mem_sound): these are the Phase 4.C set
    crux (function-application + membership), the dominant Unsupported reason from
    the 0.3 coverage. _Unblock:_ Phase 4.C — defer with the rest of the set crux.
  - The NRM `_1` result-forms + the nrm*_eq bridges that ride on NRM20–30 are
    blocked with them; the bridges for the ported NRM1–15 are tractable but low-
    value without their base rules' chain partners, so deferred too.
  Pivoting to the next independent task (2.5 Arith, deps 1.4 only).

## Session checkpoint (2026-06-18)

**Autonomous /loop reached a natural stopping point.** Delivered: Phase 0 (type
reconstruction + coverage), Phase 1 (typed foundation, no ι), Phase 2 (the entire
rule library), Phase 3 goal renderer (complete) + proof side (validated). **The
typed encoding is VALIDATED end-to-end: og 24/30, claude 38/50 sample (76%) of
goals render, type-check, AND prove** — overturning the feasibility verdict by
execution. Build-green throughout; old emit path + golden tests untouched (forked).

**Remaining work — the proof-tail (3.5c–e) — is the only substantial valuable task
left, and it needs a focused effort, not clean autonomous slices:** typed-aware
proof-term construction (suppress the bound-slot typing-evidence args + native
arith reorder + Tau_i→HT), which is PERVASIVE across translate/emit_ctx/arith_proofs/
rule_emit and ENTANGLED (evidence-drop ⇒ arith reorder must go native). It's SAFE
(a `~typed` flag, default-off, golden-guarded) but interconnected and verifies only
per-goal-class. Then the 4.C eapp/set ceiling (the 6 og drops; the known crux) and
Phase 5 cutover.  (1.3b HT η/prj-commute lemmas: likely UNUSED by this approach —
the goal renderer uses inline hprj, ported rules use htake/hdrop directly — so not
worth proving speculatively.)

**To resume:** re-run the /loop; the next focused effort is the `~typed` evidence-
suppression flag (start with one goal-class, e.g. bool, validate, then int/arith).

## Progress log

- 2026-06-18 — 0.1 done: branch `migration/typed-encoding` off 51c286c; seeds
  `native_int.lp` + `HTuple.lp` check clean; build gate green.
- 2026-06-18 — 0.2 done: `type_recon.ml(+.mli)` HM Set-code reconstruction over
  the core fragment; crux constructs surfaced as named `Unsupported` reasons (no
  ι); 13-case unit test wired into `dune runtest`. Next: 0.3 coverage harness.
- 2026-06-18 — 0.3 done: `pp2lp recon` subcommand + `recon_coverage.py`; coverage
  table filled (og 80 / prv 96 / claude 87 / apero 0 % typed). `App` dominates.
  Phase 0 complete. Next: Phase 1 typed `lp/typed/` foundation (1.1 Codes.lp).
- 2026-06-18 — 1.1 done: `lp/typed/Codes.lp` (Set codes `pow`/`prod`/`↦` on
  Stdlib; `τ(pow a)↪τ a→Prop`). Decode verified to reduce. Next: 1.2 Mem.lp.
- 2026-06-18 — 1.2 done: `lp/typed/Mem.lp` (typed `ϵ`=application, `fst`/`snd`,
  PROVED `pair_cong`/`pair_inj`, postulated `set_ext`, typed `eapp`). Membership-
  as-application + eapp typing verified. Next: 1.3 HT.lp (promote HTuple.lp).
- 2026-06-18 — 1.3 done: `lp/typed/HT.lp` (HT foundation + !!h/??h/♢h/♡h +
  cong/eq algebra, on Stdlib+Codes, no Res). prj-commutes+η → new 1.3b.
  Next: 1.4 IntZ.lp (native-ℤ arith from native_int.lp).
- 2026-06-18 — 1.4 done: `lp/typed/IntZ.lp` (12 native-ℤ arith lemmas, pure
  Stdlib.Z, ϵINT premises gone). Next: 1.5 BoolB.lp (native-𝔹 bool rules).
- 2026-06-18 — 1.5 done: `lp/typed/BoolB.lp` (bool collapses to Stdlib.Bool;
  bool_distinct/bool_cases aliased, bool_of uninterpreted). Next: 1.6 Prelude
  (aggregate 1.1–1.5 + reuse ⋀/Res — the B.lp reconciliation point).
- 2026-06-18 — 1.6a done: `lp/typed/Prelude.lp` aggregates the 5 typed modules.
  Found qualified `require B` won't re-export to consumers ⟹ 1.6b copies the
  Prop-level ⋀/Res into self-contained `typed/Res.lp`. Next: 1.6b.
- 2026-06-18 — 1.6b done: `lp/typed/Res.lp` (Stdlib-only ⋀/Res), re-exported
  unqualified via Prelude; verified coexistence + rule firing. **PHASE 1
  COMPLETE** — typed foundation self-contained, no ι, no B.lp dep. Next: Phase 2
  rule library (2.1 Conj/Disj/Impl/… Prop-level, mostly verbatim).
- 2026-06-18 — Phase 2 structure discovered: old rules/Res.lp is the shared
  foundation (eq combinators + per-connective _eq + Res-chain), ~85% Prop-level
  ⟹ added Phase 2.0 (a/b/c) before the families. 2.0a done: `typed/rules/Res.lp`
  (17 generic eq combinators) + Classic/PropExt in Prelude. Next: 2.0b.
- 2026-06-18 — 2.0b (part 1): `lp/typed/lemmas/ConjList.lp` (8 ⋀ surgery lemmas)
  ported verbatim, re-exported via Prelude. Found two `∧_assoc` (Stdlib right-nest
  vs old rules/Res left-nest); kept them separate. Next: 2.0b-ii per-connective
  `_eq` lemmas + conj2_eq.
- 2026-06-18 — 2.0b DONE: conj2_eq + 16 per-connective `_eq` lemmas (and/or/imp/
  eqv/not1) appended to `typed/rules/Res.lp`, verbatim, check clean. Only evr3_eq
  (τι) deferred → 2.2. Next: 2.0c Prop-level Res-chain rules.
- 2026-06-18 — 2.0c N/A (rest of rules/Res.lp is family-specific bridges → port
  with families). **Phase 2.0 foundation COMPLETE.** Started 2.1: Neg.lp ported
  (`typed/rules/Neg.lp`, verbatim). Next: Disj/Impl/Equiv/TrueFalse, then Conj/Axm.
- 2026-06-18 — 2.1: Disj/Impl/Equiv/TrueFalse ported verbatim (require-swap only),
  all check clean. 5/7 logical families done. Next: Conj, Axm (Tuple→HT).
- 2026-06-18 — **2.1 COMPLETE**: Conj verbatim; Axm AXM1–8 verbatim + AXM9/AXM9_1
  HT-translated (recipe: Tuple n→HT s, !!→!!h, !!_to_pi→!!h_to_pi). All 7 logical
  families check clean. Next: 2.2 Eq (Leibniz over codes + typed pair decomp).
- 2026-06-18 — 2.2 (base rules): `typed/rules/Eq.lp` EVR/EAXM/EIMP polymorphic
  over codes (`[a]`), EAXM91/92 via HT recipe; first genuine τι→codes translation,
  checks clean. Next: OPR/EQC/EQS/ECTR + _1 variants.
- 2026-06-18 — 2.2 (cont.): OPR1/2 + ECTR1–6 added (`[a]` substitution rules),
  check clean. Next: EQC (typed pairs), EQS (typed set_ext), + _1 variants.
- 2026-06-18 — 2.2 (cont.): EQC1/2 (typed pairs) + EQS1/2 + eql_set* (typed
  set_ext, eql_set_intro via HT) added, check clean. All Eq BASE rules done.
  Next: the Eq `_1` result-forms + deferred evr3/opr/pair_eq lemmas.
- 2026-06-18 — **2.2 COMPLETE**: 4 deferred bridges (typed) → rules/Res.lp; all
  ~25 Eq `_1` variants → Eq.lp; checks clean. The biggest/hardest family done.
  Next: 2.3 All+Xst→HT (the quantifier families, using the proven HT recipe).
- 2026-06-18 — 2.3: `typed/rules/All.lp` — ALL3/5/6/7/8/9 + _1 variants ported via
  HT recipe (ALL3/7/8 from seed), check clean. ALL1/2/4 split-binder deferred.
  Next: Xst.
- 2026-06-18 — 2.3 (cont.): `typed/rules/Xst.lp` — XST5/51/6/61/7/8 + _1 variants;
  typed XST bridges (xst6/7/8/61_eq) → rules/Res.lp. Both quantifier families'
  emittable rules done (split-binder ALL1/2/4 + XST1/2/3/4 deferred). Next: 2.4 Nrm.
- 2026-06-18 — 2.4 (NRM1–9): `typed/rules/Nrm.lp` (♢ logical transforms + NRM8/9
  splits) + `hinh` HT-inhabitant added to HT.lp; checks clean. Next: NRM10–30
  (eapp/membership/pinning), _1 forms, nrm*_eq bridges.
- 2026-06-18 — 2.4 (NRM10–19): ♡/♢ transforms + ∀/♡ instantiation, check clean.
  NRM1–19 done. Next: NRM20–30 (substitution/pinning/eapp/membership), _1, bridges.
- 2026-06-18 — 2.4 NRM20–30 BLOCKED (positional-pinning needs HT telescope-splice
  machinery; eapp/membership = 4.C crux; see ## Blockers). Pivoted to 2.5 Arith:
  AR8/AR9/AR12 ported from the seed (native ℤ), check clean. Next: rest of AR1–13.
- 2026-06-18 — 2.5 (cont.): AR1/AR10/AR11 + ar1_eq/AR1_1 (Stdlib-only), check
  clean. AR1/8/9/10/11/12 done. AR2–7/13 need IntZ extensions (discrete/
  add_leq_zero/one_not_leq_zero/gt) — next slice.
- 2026-06-18 — 2.5 (cont.): extended IntZ (Z_add_leq_zero/Z_one_not_leq_zero/
  Z_discrete/one_le_pos); ported AR2/3/4/5/6/7/13. **ALL base AR1–13 done.** Next:
  AR `_1` result-forms + AR3 forward-normalisation helpers, then 2.6 Bool.
- 2026-06-18 — **2.5 COMPLETE**: AR3 helpers (leq_zero_eq/not_leq_of_sub1/ar3f_eq/
  sub_leq_eq/ar3_bridge_neg/AR3') + all AR `_1` variants ported, check clean. The
  whole Arith family is done (native ℤ). Next: 2.6 Bool (last Phase-2 family).
- 2026-06-18 — **2.6 COMPLETE → PHASE 2 rule library DONE.** `typed/rules/Bool.lp`
  (all BOOL rules + _1; ϵ BOOL dropped, native 𝔹), checks clean. Typed rule library
  complete except deferred NRM20–30 (blocked) + split-binder ALL1/2/4/XST1–4. Next:
  **Phase 3 — emitter rewire** (thread type_recon, emit typed HT/ℤ/𝔹/ϵ/pairs).
- 2026-06-18 — Phase 3 STARTED: decided the architecture (FORKED typed-emit path —
  new OCaml modules alongside old, old emitter+goldens stay green; validate by
  emit + lambdapi check; walking-skeleton on z4_ar13_squeeze first). Refined the 3.x
  plan. Landed `Type_recon.givens` (per-goal Gn:Set indices for the goal header) +
  4 unit tests; build/runtest/test_cli green. Next: 3.1 emit_typed skeleton.
- 2026-06-18 — 3.1 done + 3.2 (goal side): `emit_typed.ml` + `typed-emit` CLI;
  quantifier-free goal renderer emits the typed goal DECLARATION; **17/30 og typed
  goals lambdapi-check** (3 fail, 10 dropped binders/App). Old paths green. Next:
  HT binders + chase the 3 failures, then the proof side.
- 2026-06-18 — 3.2 DONE: VRAI/FAUX→⊤/⊥ fix (og 20/30), reconstruct_full bound
  codes, HT binder rendering (og 24/30), var sanitization. Goal renderer complete:
  render-reach = recon coverage (claude 1045/1207, prv 67/70), sample checks 25/25.
  **NEXT: the PROOF side** (translate/rule_emit → typed proof terms) — the big one.
- 2026-06-18 — PROOF-SIDE: added `typed/Rules.lp` (Prelude + 14 rule files). OLD
  proof + header swap → typed.Rules checks 20/30 og. **BUT corrected: prv 0/70,
  claude 0/60** — header swap is free only for purely-propositional goals (og has
  them, prv/claude don't: their goals render τι/Tuple/!!). So the real proof side
  needs the FULL typed proof emit (typed goal + typed proof term), via parameter-
  izing Lp_tree.pp. Structure reused; term rendering is the work. Not a rewrite.
- 2026-06-18 — 3.5a+b: parameterized Lp_tree.pp by a `backend` (default pp_lp,
  golden green); built `Emit_typed.emit_symbol` + `typed-proof` CLI (typed goal +
  reused proof term, typed backend). Fixed And→⋀ (snoc-list, not native ∧). **og
  full typed proofs 20/30** via the proper interface. Next: 3.5c–e for the 10
  non-propositional (Tau_i→HT, evidence-drop, from_int→native).
- 2026-06-18 — 3.5: fixed opaque-givens bug → **og 24/30 (=render, 0 fail).**
  VALIDATION sample: **claude 38/50 (76%), prv 9/40** typed proofs check end-to-end.
  The approach is validated for the main corpus (goals render+typecheck+PROVE).
  Remaining: 3.5c–e (evidence-drop/Tau_i→HT/from_int→native) for prv's diverse rules.
