# Prior work and scope of the claim

The [manuscript](Manuscript/harmonic-remainder.tex) gives a full bibliography with source locations. This guide separates the known identity, the consequences of earlier estimates and the particular inequality for which a prior reference would be useful.

## The floor was already known

- **Clark Kimberling, OEIS A227581:** [Comment (3)](https://oeis.org/A227581/internal) asks for the integer part of the reciprocal defined on the diagonal tₙ = n(n+1). Comment (4) has a different denominator and concerns [A227582](https://oeis.org/A227582/internal).
- **Earlier formal proof:** [Left to Solve](https://lefttosolve.com/p/oeis-a227581) credits `@Aryan-Poonacha` using Codex with a Lean solution dated 28 November 2026. The [public review record](https://expositions.dev/proofs/oeis-a227581/) displays the full statement. In the [pinned Lean source](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/86ee1c2fc86192817cf104e426f2bf7cf9c34b67/proofs/oeis-a227581.lean), `HarmonicDiagonal.gap` places Dₙ strictly between 1/(6tₙ + 1) and 1/(6tₙ). The statement `OMA.solution` includes the floor. The present proof uses the same basic cancellation of logarithms.

## What follows from earlier analysis

- **Chao-Ping Chen (2019):** [Asymptotic series related to Ramanujan’s expansion for the harmonic number](https://www.ias.ac.in/article/fulltext/pmsc/129/05/0077), Theorem 1, equation (20), page 6. Put 2m = tₙ, use the digamma recurrence and invert to obtain the expansion displayed here.
- **Chao-Ping Chen and Feng Qi (2003):** [The best bounds of harmonic sequence](https://arxiv.org/html/math/0306233), equation (27) and the following text. This gives strict decrease of the ordinary reciprocal correction.
- **Mark B. Villarino (2008):** [Ramanujan’s harmonic number expansion into negative powers of a triangular number](https://www.emis.de/journals/JIPAM/images/245_07_JIPAM/245_07_www.pdf), Theorems 1.1 and 1.8. Combining the correction monotonicities with the calculation in the manuscript gives decrease of Fₙ. The manuscript separately proves the needed estimates rather than relying on the derivative display discussed there.
- **Chao-Ping Chen and Qin Wang (2019):** [Asymptotic expansions and continued fraction approximations for harmonic numbers](https://pefmath.etf.bg.ac.rs/vol13num2/AADM-Vol13-No2-569-582.pdf), Corollary 1.1 and Theorem 2.1. Their continued fraction concerns the triangular harmonic error. Here the shift is formed after combining two errors and taking a reciprocal.

The expansion obtained from Chen’s equation (20) is

```math
F_n=\frac35+\frac{341}{350t_n}-\frac{2789}{3500t_n^2}+O(t_n^{-3}).
```

This determines the limiting shift because (2789/3500)/(341/350) = 2789/3410. An asymptotic formula alone does not constrain an arbitrary finite set of initial values. Likewise, strict decrease of Fₙ does not determine the sign of the difference

```math
A_{n+1}-A_n=
\frac{c(F_n-F_{n+1})}{(F_{n+1}-b)(F_n-b)}
-(t_{n+1}-t_n).
```

## The question for reviewers

Does a published inequality, perhaps a signed remainder estimate for a continued fraction, imply that this difference is positive at every positive integer? A proof of the floor, a formal series or a bound valid only for large n would not by itself settle that comparison.

The search included public proof records, journal articles, preprints, OEIS, zbMATH Open and the [NIST Digital Library of Mathematical Functions](https://dlmf.nist.gov/5.9). It was not exhaustive. Google Scholar and MathSciNet publication searches were not completed. Access to [Berndt’s book](https://link.springer.com/book/10.1007/978-1-4612-1624-7) was limited to a preview, and the records for [Mortici and Villarino](https://ideas.repec.org/a/eee/apmaco/v251y2015icp423-430.html) and [Wang](https://link.springer.com/article/10.1007/s00025-018-0920-8) were checked only at abstract or metadata level. No claim of novelty follows from the absence of an exact match.
