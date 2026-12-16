# Reproducing the results

Run all commands from the repository root, not from this directory. The formal proof and the numerical search are separate: each can be run without the other. No remote input or network access is needed after installing the dependencies.

## Check the proofs

The tested environment used GNU Make, Coq 8.20.1 with its matching standard library, Coquelicot 3.4.3 and OCaml 5.4.0. The distribution packages on the test system were `coq` and `libcoq-coquelicot`. See the [Coq 8.20.1 command manual](https://rocq-prover.org/doc/V8.20.1/refman/practical-tools/coq-commands.html) and [Coquelicot documentation](https://coquelicot.gitlabpages.inria.fr/coquelicot/).

```sh
make formal
```

The [Makefile](../Makefile) recompiles every source in order, without quick compilation. It then runs `coqchk -silent -o Result Sharp` from the `Proofs` directory. Compare the exit status and assumptions with [the recorded output](formal-run.txt).

| Source | What to inspect |
|---|---|
| [Steps.v](../Proofs/Steps.v) | The four original derivative signs and one-step comparisons |
| [Corrections.v](../Proofs/Corrections.v) | The harmonic sum `har`, the real product `tt`, and `euler` constructed as a limit rather than postulated |
| [Gap.v](../Proofs/Gap.v) | Definitions of `gap` and `rest`, positivity, the first pair of bounds, decrease and the floor |
| [Result.v](../Proofs/Result.v#L57) | `reviewed_theorem`, the combined integer statement corresponding to Theorem 1 |
| [Refined.v](../Proofs/Refined.v) | Higher-order estimates and `refined_gap` |
| [Sharp.v](../Proofs/Sharp.v#L225) | `adjust` is the exact shift. `sharp_integer_shifts` gives its strict increase, limit, bounds, equality at one and both best-constant equivalences in Theorem 5. |

Each final theorem ends with `Print Assumptions`. The recorded output lists the following library assumptions, with no project-defined axioms or admitted proofs:

```text
ClassicalDedekindReals.sig_not_dec
ClassicalDedekindReals.sig_forall_dec
FunctionalExtensionality.functional_extensionality_dep
Classical_Prop.classic
```

The separate checker summarizes a wider context that includes primitive machine integers and strings. It reports no use of type-in-type, unsafe fixpoints or assumed positivity. The Coquelicot import produces a warning about alternative coercion paths for `Rbar`. It is retained in the log.

Compare the definitions and the positive-index hypotheses with the [paper](../Manuscript/harmonic-remainder.tex). Coq checks formal statements, not the interpretation of the definitions, the historical claims, or the proof in prose. Theorem 6 and Proposition 7 about real inputs are **not** part of the Coq result.

## Run the computational checks

The recorded run used CPython 3.14.8, python-flint 0.9.0 with FLINT 3.6.0, SymPy 1.14.0 and mpmath 1.3.0. To reproduce it in an isolated environment on a POSIX system:

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r Verification/requirements.txt
make numeric
```

The [program](audit.py) uses symbolic identities, exact rational arithmetic and [Arb real balls](https://python-flint.readthedocs.io/en/latest/arb.html). The required inequalities must be certified by the enclosures. An inconclusive comparison fails the run. The code uses explicit checks, not Python assertions that could be disabled.

| Test | Scope of the [recorded run](numeric-run.txt) |
|---|---|
| Algebra | Seven residuals and their derivatives, moments, inversion and polynomial certificates |
| Exact rational intervals | First 256 indices, with 255 adjacent comparisons of each sequence |
| Dense real-ball tests | 1,000,000 positive integer indices and 999,999 adjacent comparisons of each sequence |
| Scattered tests | 4,096 adjacent pairs, seed 227581, starting bit lengths 21 to 256 |
| Extreme indices | 12 triples centered at powers of ten through 10¹⁰⁰⁰, up to 40,024 bits of precision |
| Real extension | 4,097 grid points on [1,5], plus √2 and π. Separate rational and digamma tests at 9/8. |

To run just the exact symbolic identities and the rational comparisons for indices 1 through 5 and 9/8:

```sh
python -c 'from Verification.audit import algebra, shift_boxes; algebra(); shift_boxes()'
```

The binary64 examples deliberately lose precision by subtracting nearly equal quantities. Their errors are negative controls, not counterexamples, and may differ across platforms. The numerical tests do not prove the universal claims.

## Build the manuscript

With both proof and Python toolchains installed, `make verify` runs the two checks and compares the embedded Python listing in Appendix C with `Verification/audit.py`. The listing check needs `awk` and `cmp`. To run that comparison alone, use `make listing`.

```sh
make verify
make typeset
```

The second command runs pdfLaTeX twice without shell escape. It builds `Manuscript/harmonic-remainder.pdf` from the [self-contained source](../Manuscript/harmonic-remainder.tex). The tested build used TeX Live 2025 with Latin Modern, AMS math and theorem packages, geometry, booktabs, tabularx, microtype, fancyhdr, xcolor, listings, url and hyperref. The complete derivation of the optimal shifts is on pages 6 and 7 of that build.
