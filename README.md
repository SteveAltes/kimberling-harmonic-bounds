# Optimal Rational Bounds for the Reciprocal Remainder in Kimberling’s Harmonic-Number Identity

[Kimberling’s floor identity](https://oeis.org/A227581/internal) tells us the integer part of a reciprocal built from harmonic numbers. What about the digits after the decimal point? For example, at **n = 10** the [known identity](https://lefttosolve.com/p/oeis-a227581) places the number between 660 and 661. The bounds here put it between **660.60879177 and 660.60879496**, rounding the endpoints outward.

[Read the integer proof](Manuscript/README.md) · [Full manuscript (LaTeX)](Manuscript/harmonic-remainder.tex) · [Coq theorem](Proofs/Sharp.v#L225) · [Reproduce the checks](Verification/README.md)

## The result

For a positive integer n, write Hₖ for the kth harmonic number and γ for Euler’s constant. Let

```math
t_n=n(n+1),\qquad H_k=\sum_{j=1}^k\frac1j,\qquad
D_n=\gamma+H_{t_n}-2H_n.
```

The reciprocal has integer part 6tₙ. Its fractional part Fₙ decreases strictly to 3/5. Define Aₙ to be the shift that makes the following formula exact:

```math
F_n=\frac1{D_n}-6t_n=b+\frac{c}{t_n+A_n},
\qquad b=\frac35,\qquad c=\frac{341}{350}.
```

**Theorem 5.** The shifts Aₙ increase strictly from α to the limit β, where

```math
\alpha=A_1=\frac{c}{(\gamma-1/2)^{-1}-12-b}-2\approx 0.777800413,
\qquad
\beta=\frac{2789}{3410}\approx 0.817888563.
```

Consequently, for every positive integer n,

```math
\boxed{\displaystyle b+\frac{c}{t_n+\beta} < F_n \le b+\frac{c}{t_n+\alpha}.}
```

These are the **best constant shifts** with b and c fixed and the denominator positive for every n. Increasing α breaks the upper bound at n = 1, the only case of equality. Decreasing β breaks the lower bound for all sufficiently large n.

## Why the result is about integers

The proof traps each Aₙ in a short interval. From n = 5 onward, the gap between consecutive products tₙ is large enough that the intervals cannot overlap. Exact rational comparisons cover the first four steps.

This spacing matters. If harmonic numbers are extended to real arguments using the [digamma function](https://dlmf.nist.gov/5.4), the shift at 9/8 lies strictly between 0.777659 and 0.777660. That is smaller than α, so the best integer upper bound already fails between 1 and 2.

## What is known and what needs review

The floor identity has an [earlier Lean proof](https://expositions.dev/proofs/oeis-a227581/). [Chen’s 2019 expansion, equation (20)](https://www.ias.ac.in/article/fulltext/pmsc/129/05/0077), determines the limiting constants after inversion. The question for independent review is whether an earlier theorem already implies the strict increase of Aₙ at **every** positive integer. See the [comparison with prior work](References.md).

The proofs here are AI-assisted and have not been independently peer reviewed. The repository makes no claim of priority. The [AI disclosure](AI-Disclosure.md) distinguishes the formal proofs, computations and literature assessment.

## Verify the mathematics

With Coq 8.20.1 and Coquelicot 3.4.3 installed, run this from the repository root:

```sh
make formal
```

This compiles all six [Coq sources](Proofs/) and runs `coqchk -silent -o Result Sharp`. [Theorem 1](Proofs/Result.v#L57) covers the positive gap, remainder bounds, monotonicity, floor and limits. [Theorem 5](Proofs/Sharp.v#L225) covers the increasing shifts, limit, optimal bounds and equality at the first index. Neither proof uses the numerical tests.

For the separate Python checks, the typesetting command and the limits of the formal verification, see the [reproduction guide](Verification/README.md). The [full manuscript](Manuscript/harmonic-remainder.tex) also proves the real interpolation and its counterexample, which are not formalized in Coq.
