# pp2lp

`pp2lp` reconstructs proofs found by the *Predicate Prover* (PP) of
[Atelier B](https://www.atelierb.eu) in
[Lambdapi](https://github.com/Deducteam/lambdapi), a proof assistant for the
λΠ-calculus modulo rewriting. PP is closed-source; `pp2lp` lets its results be
checked independently.

```
formula ─▶ .but ─▶ PP ─▶ .trace ─▶ REPLAY ─▶ .replay ─▶ pp2lp ─▶ .lp ─▶ lambdapi check
           └──────── Atelier B (pp2lp gen) ────────┘     └ pp2lp run ┘   └ pp2lp check ┘
```

- `lp/` — the Lambdapi side: `B.lp` is the trusted base, `rules/*.lp` states
  each PP inference rule as a symbol and proves it sound, `lemmas/*.lp` holds
  the supporting lemmas.
- `ocaml/` — the engine: parses a `.replay`, rebuilds the proof tree, emits a
  Lambdapi proof script.
- `pp2lp` — the command-line driver (Python, standard library only).
- `lp/bench/` — the benchmark suites.
- `tex/paper/` — the paper.

## Requirements

| to …                         | you need                                                                 |
|------------------------------|--------------------------------------------------------------------------|
| translate and check proofs   | Linux or macOS · Python ≥ 3.9 · [opam](https://opam.ocaml.org) ≥ 2.1 · GMP headers |
| … installed through opam     | OCaml ≥ 4.14 · dune ≥ 3.20 · menhir · zarith · **lambdapi 4.0.0** · **lambdapi-stdlib 2.0.0** |
| regenerate traces/replays    | Atelier B 24.04.2 Community Edition — optional (see [Atelier B](#atelier-b)) |
| build the paper              | TeX Live with LuaLaTeX, biber, latexmk (see [Paper](#paper))              |

Tested with OCaml 5.5.2 and 4.14.2, dune 3.24–3.25, lambdapi 4.0.0 and
lambdapi-stdlib 2.0.0 on Ubuntu 26.04 (x86-64).

The two Lambdapi versions matter. `pp2lp check` reads the proof state that
lambdapi prints with an error, which needs lambdapi ≥ 4.0.0; and the proofs in
`lp/` use Stdlib lemma names and rewrite rules that change between Stdlib
releases, so the Stdlib is pinned to 2.0.0.

## Install

GMP headers, for zarith: `sudo apt install libgmp-dev` (Debian/Ubuntu) or
`brew install gmp` (macOS).

Then, from the repository root:

```sh
./pp2lp install
```

This creates an opam switch local to this directory (`_opam/`) holding OCaml,
dune, menhir, zarith, lambdapi 4.0.0 and lambdapi-stdlib 2.0.0, and finishes by
running `./pp2lp doctor`. It takes about 15 minutes, mostly compiling OCaml and
lambdapi, and touches none of your other opam switches. Run it again at any
time to bring the switch back to the pinned versions.

`./pp2lp` runs in that switch by itself, whichever switch your shell has
active, so nothing has to be done in a new terminal. (A shell does not select a
local switch on its own; to call `lambdapi` or `dune` by hand, use `eval $(opam
env)` or `opam exec --switch=. -- lambdapi …`. `PP2LP_NO_LOCAL_SWITCH=1` turns
the behaviour off.)

<details>
<summary>What <code>install</code> runs, and using a switch you already have</summary>

```sh
opam switch create . 5.5.2 --deps-only -y \
  --repos default,lambdapi=https://github.com/deducteam/opam-lambdapi-repository.git
```

The second repository is where `lambdapi-stdlib` is published;
`./pp2lp install --ocaml VERSION` picks another compiler (≥ 4.14).

To use an existing switch instead — only if that switch can hold exactly
lambdapi 4.0.0 and lambdapi-stdlib 2.0.0; a Stdlib installed from a git
checkout, or pinned for other work, will not do:

```sh
opam repository add lambdapi https://github.com/deducteam/opam-lambdapi-repository.git
opam install . --deps-only
```

</details>

To check a setup at any time:

```sh
./pp2lp doctor
```

`doctor` lists each tool it found with its version, says which opam switch and
which Stdlib are in use and whether that Stdlib is release 2.0.0, type-checks
the `lp/` library, and exits non-zero if translating and checking cannot work.

## Use

```sh
./pp2lp run og          # translate the 30 replays of the og suite to .lp   (< 1 s)
./pp2lp check og        # type-check them with lambdapi                     (~ 5 s)
./pp2lp check og/01     # one benchmark, with the full failure report if it fails
```

`run` builds the engine first and writes each `NAME.lp` next to its
`NAME.replay`; `check` type-checks those files. Both take a suite (`og`, `prv`,
`claude`, `apero-mini`) or `SUITE/NAME`, run in parallel, and exit non-zero iff
a benchmark fails. Summaries are written to `lp/bench/results/`.

```sh
./pp2lp run prv -q && ./pp2lp check prv -q       # summary only
./pp2lp check claude --filter 'ar4' --timeout 60 # a subset, with a larger budget
./pp2lp triage claude                            # cluster the last run's failures
./pp2lp <command> --help
```

The check budget is 20 CPU-seconds per benchmark (`PP2LP_CHECK_TIMEOUT`, or
`--timeout`); a benchmark over budget is reported as a timeout, not a failure.

### Suites

| suite        | contents                                            | in the repository                  | to run it you need |
|--------------|-----------------------------------------------------|------------------------------------|--------------------|
| `og`         | 30 hand-picked replays                              | `.trace` + `.replay`               | nothing more       |
| `prv`        | proof-rule validation goals                         | `.but` (PP input) + `.trace` + `.replay` | nothing more |
| `claude`     | ~2300 synthetic goals (`lp/bench/claude/goals.txt`) | `.but` + `.trace` + `.replay`      | nothing more       |
| `apero-mini` | industrial proof obligations from CLEARSY's dataset | nothing (regenerable)              | dataset + `gen`    |

`og`, `prv` and `claude` ship PP's traces and the replays expanded from them,
so translating and checking them needs no Atelier B. The files were produced by
Atelier B 24.04.2 Community Edition and the vendored `REPLAY.kin`; generation
is deterministic, so with Atelier B installed they can be reproduced from the
`.but` inputs and compared:

```sh
./pp2lp gen prv --only traces,replays --force      # ~ 1 min
./pp2lp gen claude --only traces,replays --force   # ~ 15 min
git status lp/bench                                # no change expected
```

Not every goal has a replay: PP proves 100 of the 123 `prv` goals, and REPLAY
yields a complete replay for 70 of those (the rest are truncated upstream and
dropped by `gen`). On the current toolchain `og` and `prv` check in full, and
`claude` checks 2313 of 2324, with 11 known failures (`./pp2lp triage claude`).

`apero` is generated from the CLEARSY proof-obligation dataset
([doi:10.5281/zenodo.7050797](https://doi.org/10.5281/zenodo.7050797)),
unpacked at `vendor/apero/pog`: `./pp2lp gen apero`, then `./pp2lp gen apero-mini`.

## Atelier B

Needed only for `pp2lp gen`, that is, to regenerate traces and replays or to
build the `apero` suites. It does not run everywhere (it failed on an
Apple-silicon Mac we tried), which is why `og`, `prv` and `claude` ship their
replays. Install the free
[Atelier B 24.04.2 Community Edition](https://www.atelierb.eu/en/atelier-b-support-maintenance/download-atelier-b/).
`pp2lp` uses two things from it — `bin/krt` and `bin/PP.kin` — and looks for
them, in order, in `$ATELIERB_HOME/bin`, next to a `krt` on `PATH`, in
`/opt/atelierb-*/bin`, in `~/atelierb/bin`, and in a macOS application bundle.
If `./pp2lp doctor` does not find them, set `ATELIERB_HOME` to the directory
that contains `bin/`.

`REPLAY.kin`, which expands a trace into a replay, is not part of the Atelier B
distribution; CLEARSY's build is vendored in `vendor/atelierb/` for Linux
x86-64 and macOS.

Without root access the Debian package can be unpacked instead of installed:

```sh
dpkg-deb -x atelierb-free-24.04.2-ubuntu-26.04.deb /tmp/ab
mv /tmp/ab/opt/atelierb-free-24.04.2 ~/atelierb
```

**Ubuntu 26.04.** The `krt` in the 24.04.2 package for Ubuntu 26.04 is linked
against ICU 74, which that release no longer provides (`krt: error while
loading shared libraries: libicuuc.so.74`). Put the two libraries from Ubuntu
24.04's `libicu74` package in Atelier B's own `lib/` directory; `pp2lp` adds
that directory to the loader path when it runs `krt`:

```sh
curl -LO http://archive.ubuntu.com/ubuntu/pool/main/i/icu/libicu74_74.2-1ubuntu3.2_amd64.deb
dpkg-deb -x libicu74_74.2-1ubuntu3.2_amd64.deb /tmp/icu
cp -a /tmp/icu/usr/lib/x86_64-linux-gnu/libicu{uc,data}.so.74* ~/atelierb/lib/   # or /opt/atelierb-free-24.04.2/lib/ (sudo)
```

## Paper

```sh
./pp2lp paper                 # build tex/paper/pp2lp.pdf; reports pages and LaTeX warnings
./pp2lp paper watch           # rebuild on every save
./pp2lp paper pages --limit 16   # total and body pages; fails if the body is over the limit
./pp2lp paper results         # regenerate the benchmark numbers (results-data.tex)
./pp2lp paper open
./pp2lp paper clean
```

It needs LuaLaTeX, biber and latexmk:

```sh
sudo apt install texlive-luatex texlive-latex-extra texlive-science \
                 texlive-fonts-extra texlive-bibtex-extra biber latexmk
```

On macOS, MacTeX has all of it. The listings are set in Ioskeley Mono when that
font is installed and in DejaVu Sans Mono (part of TeX Live) otherwise.

`build` does not touch the benchmark numbers: `results-data.tex` is committed,
and `paper results` (or `paper --results`) rewrites it from
`lp/bench/results/*.json`, which it does only when the results of all four
suites are present.

## Development

```sh
cd ocaml && dune build && dune runtest      # engine + golden tests (replay → .lp)
python3 lp/bench/test_cli.py                # driver self-tests
./pp2lp run og -q && ./pp2lp check og -q    # smoke test
```

`CLAUDE.md` documents the source layout, the error codes, and the driver in
more detail.

## Troubleshooting

- **`the lp/ library does not type-check with this lambdapi + Stdlib`** — the
  Stdlib in use is not release 2.0.0; `./pp2lp doctor` shows which one it is.
  An error in `lemmas/Zmul.lp` (`Unknown symbol *_assoc`) means an older
  Stdlib; one in `lemmas/Int.lp` means a newer one, such as a git checkout
  (the definition of `≤` on ℤ changed after 2.0.0). Run `./pp2lp install`
  rather than upgrading the switch you have.
- **`File "….lpo" is incompatible with current binary`** — object files left by
  another lambdapi build. `pp2lp` drops and rebuilds those of `lp/` by itself;
  for the Stdlib's, run `./pp2lp clean`.
- **`dune build` fails on `zarith`/`gmp.h`** — install the GMP headers (above).
