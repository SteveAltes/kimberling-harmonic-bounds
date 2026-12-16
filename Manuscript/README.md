# Proof of the optimal integer bounds

This is a short proof of Theorems 1 and 5 in the [full manuscript](harmonic-remainder.tex). The manuscript also gives an integral proof, the real counterexample, a comparison with earlier work and the complete computational appendix. The [Coq development](../Proofs/) follows the elementary proof given here.

## The two sequences

For positive integers n define

```math
\begin{aligned}
H_m&=\sum_{j=1}^m 1/j, & \gamma&=\lim_{m\to\infty}(H_m-\log m), \\
t_n&=n(n+1), & D_n&=\gamma+H_{t_n}-2H_n,\\
F_n&=D_n^{-1}-6t_n, & A_n&=\frac{c}{F_n-b}-t_n,
\end{aligned}
\qquad b=\frac35,\quad c=\frac{341}{350}.
```

We will justify both divisions. The first result is that Fₙ decreases strictly to b and is less than 1, so it is the fractional part of the reciprocal. The sharper result is that **Aₙ increases strictly** from α = A₁ to β = 2789/3410. Since a larger shift gives a smaller fraction, it follows that

```math
b+\frac{c}{t_n+\beta}< F_n\le b+\frac{c}{t_n+\alpha}.
```

The proof has two interval comparisons. A coarse one separates consecutive Fₙ. A finer one separates consecutive Aₙ, but only once n reaches 5.

## Controlling the harmonic errors

The familiar bounds 1/(m+1) < log(1+1/m) < 1/m show that the sequence defining γ decreases and is bounded below by zero. Set

```math
E_m=H_m-\log m-\gamma,\qquad
R_n=H_n-\tfrac12\log t_n-\gamma.
```

Both tend to zero, since Rₙ differs from Eₙ by −log(1+1/n)/2. The logarithms cancel exactly:

```math
D_n=E_{t_n}-2R_n.
```

The following comparison will be used repeatedly. If two sequences tend to zero and the drop from each term to the next is strictly smaller for the first sequence, then the first is strictly smaller term by term. Indeed, the second minus the first strictly decreases to zero, and so is positive.

Define the polynomials

```math
\begin{aligned}
p(x)&=x/2-x^2/12,& q(x)&=p(x)+x^4/120,\\
p_6(x)&=q(x)-x^6/252,\\
P(x)&=x/6-x^2/30+4x^3/315,& Q(x)&=P(x)-x^4/105,\\
P_5(x)&=Q(x)+16x^5/1155,& Q_6(x)&=P_5(x)-1528x^6/45045.
\end{aligned}
```

For E use x = 1/m. For R use x = 1/(n+1), in which case the reciprocal products at n and n+1 are respectively x²/(1−x) and x²/(1+x). Subtract the actual drops from those of the approximating polynomials:

```math
\begin{aligned}
B_f(x)&=f(x)-f(x/(1+x))-\log(1+x)+x/(1+x),\\
C_f(x)&=f(x^2/(1-x))-f(x^2/(1+x))-\tfrac12\log((1+x)/(1-x))+x.
\end{aligned}
```

Every residual vanishes at zero. Differentiating and collecting terms gives

```math
\begin{aligned}
B_p'&=-\frac{x^4}{6(1+x)^3},\\
B_q'&=\frac{x^6(x^2+5x+5)}{30(1+x)^5},\\
B_{p_6}'&=-\frac{x^8(5x^4+35x^3+98x^2+126x+63)}{210(1+x)^7},\\
C_P'&=\frac{8x^8(9-x^2)}{105(1-x^2)^4},\\
C_Q'&=-\frac{32x^{10}(5-x^2)}{105(1-x^2)^5},\\
C_{P_5}'&=\frac{32x^{12}(191-26x^2-5x^4)}{1155(1-x^2)^6},\\
C_{Q_6}'&=-\frac{128x^{14}(3045+266x^2-255x^4)}{15015(1-x^2)^7}.
\end{aligned}
```

The B derivatives have signs −, +, − for 0 < x ≤ 1. The C derivatives have signs +, −, +, − for 0 < x ≤ 1/2. By the mean value theorem each residual has its derivative’s sign. The comparison above gives, with t = tₙ,

```math
\begin{aligned}
p(1/m)& < E_m < q(1/m),& p_6(1/m)& < E_m,\\
Q(1/t)& < R_n < P(1/t),& Q_6(1/t)& < R_n < P_5(1/t).
\end{aligned}
```

These are inequalities at every index, not just truncations of an asymptotic series. See [Steps.v](../Proofs/Steps.v), [Corrections.v](../Proofs/Corrections.v) and [Refined.v](../Proofs/Refined.v).

## The first interval comparison

Because the coefficient of Rₙ is negative, its upper estimate contributes to the lower estimate for Dₙ. Subtracting gives

```math
L(t)=\frac{210t^2-21t-32}{1260t^3} < D_n < U(t)=L(t)+\frac{23}{840t^4}.
```

Put y = t−2. The numerator of L is 210y² + 819y + 766, so Dₙ is positive. Direct multiplication gives

```math
\begin{aligned}
1-\left(6t+b+\frac{c}{t+2}\right)U(t)
&=\frac{169302y^2+421622y+113527}{882000t^4(t+2)},\\
\left(6t+b+\frac{c}{t-1}\right)L(t)-1
&=\frac{57729y+111266}{441000t^3(t-1)}.
\end{aligned}
```

Both right sides are positive. Inverting yields

```math
b+\frac{c}{t+2} < F_n < b+\frac{c}{t-1}.
```

In particular, Fₙ > b and Aₙ is defined. For s = tₙ₊₁ we have s−t = 2(n+1) ≥ 4, so s−1 > t+2. Thus the upper bound at the next index is strictly below the current lower bound. The squeeze theorem gives both Fₙ → b and tₙ(Fₙ−b) → c.

For the upper endpoint, exact harmonic sums give D₁ = D₂ + 1/20. Hence D₁ > L(6) + 1/20 = 2101/27216 > 1/13, so F₁ < 1. Strict decrease now gives 0 < Fₙ < 1 for every positive n, proving the [known floor identity](https://lefttosolve.com/p/oeis-a227581). This completes [Theorem 1](../Proofs/Result.v#L57).

## The second interval comparison

Use the higher-degree estimates with the same direction of subtraction. Define

```math
\begin{aligned}
V(t)&=U(t)-\frac{32}{1155t^5},\\
L_*(t)&=V(t)-\frac{1}{252t^6}, &
U_*(t)&=V(t)+\frac{3056}{45045t^6}.
\end{aligned}
```

Then L∗(t) < Dₙ < U∗(t). To compare the shift with a proposed constant w > −2, put

```math
T(t,w,d)=cd-(t+w)\bigl(1-(6t+b)d\bigr).
```

This is strictly increasing in d because its slope is c + (t+w)(6t+b) > 0. At the actual gap it factors as

```math
T(t,w,D_n)=(A_n-w)(F_n-b)D_n.
```

The last two factors are positive, so the sign tells us which side of w contains Aₙ. For n ≥ 5 put y = t−30 and

```math
K=\frac{791675}{2441901},\qquad
a_-(t)=\beta-\frac{K}{t-4},\qquad
a_+(t)=\beta-\frac{K}{t+7}.
```

Both comparison shifts exceed −2. The following identities, also checked in [Sharp.v](../Proofs/Sharp.v), are obtained by clearing denominators:

```math
\begin{aligned}
22563165240t^6(t-4)\, T(t,a_-(t),L_*(t))
={}&586114045t^3+11986539039t^2\\
&+5800312494t+542106730,\\[4pt]
-97773716040t^6(t+7)\, T(t,a_+(t),U_*(t))
={}&11952353523y^3+836778509826y^2\\
&+17710072415508y+100848323819576.
\end{aligned}
```

The right sides are positive. Monotonicity in d transfers the signs to Dₙ and proves

```math
\beta-\frac{K}{t-4} < A_n < \beta-\frac{K}{t+7}\qquad(n\ge5).
```

Now s−t ≥ 12, so s−4 > t+7. That extra unit is enough to separate the intervals:

```math
A_n < a_+(t) < a_-(s) < A_{n+1}.
```

Both endpoints tend to β. This proves the limit and all comparisons from the fifth index onward.

## The first four comparisons

The refined bounds at t = 30 give

```math
d_-=\frac{319638377}{57736800000} < D_5 <
\frac{363588660307}{65675610000000}=d_+.
```

In subtracting D₅ from Dₙ, Euler’s constant cancels. This gives an exact rational translation:

```math
D_n=D_5+\delta_n,\qquad \delta_n=H_{t_n}-2H_n-H_{30}+2H_5.
```

All entries in the table are exact. For each row, substitution gives a positive value of T at the lower pair and a negative value at the upper pair:

```math
T(t_n,l,d_-+\delta_n)>0,\qquad T(t_n,u,d_++\delta_n)<0.
```

| n | tₙ | δₙ | 10,000 l | 10,000 u |
|---:|---:|---:|---:|---:|
| 1 | 2 | 166948058573/2329089562800 | 7778 | 7779 |
| 2 | 6 | 50493580433/2329089562800 | 7870 | 7880 |
| 3 | 12 | 19153378163/2329089562800 | 7980 | 7990 |
| 4 | 20 | 1417709/515057400 | 8040 | 8050 |
| 5 | 30 | 0 | 8050 | 8090 |

It follows that l < Aₙ < u for each row. The last two intervals share an endpoint, but neither contains it. Therefore A₁ < A₂ < A₃ < A₄ < A₅. See the [five Coq comparisons](../Proofs/Sharp.v#L102).

## Optimality

The infimum of the shifts is α = A₁, attained only at n = 1. The supremum is β, not attained. Since D₁ = γ−1/2, we have

```math
\alpha=\frac{c}{(\gamma-1/2)^{-1}-12-b}-2.
```

For fixed n the curve Cₙ(w) = b + c/(tₙ+w) is strictly decreasing on w > −2. Using Fₙ = Cₙ(Aₙ) gives

```math
\begin{aligned}
\bigl[C_n(w) < F_n\ \text{for every }n\ge1\bigr]&\iff w\ge\beta,\\
\bigl[F_n\le C_n(w)\ \text{for every }n\ge1\bigr]&\iff w\le\alpha.
\end{aligned}
```

This proves both optimality assertions of [Theorem 5](../Proofs/Sharp.v#L225). They concern only the indicated one-parameter family. The [full manuscript](harmonic-remainder.tex) proves that the optimal integer upper bound fails for the real interpolation at 9/8.

[Back to the overview](../README.md) · [Prior work](../References.md) · [Reproduce the checks](../Verification/README.md)
