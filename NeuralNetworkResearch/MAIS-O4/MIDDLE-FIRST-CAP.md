# Exact equilateral plateaus at three activation probabilities

Let $q=1-S$ and $v=q/3-q^2/4$. For each $q_0\in\{1/4,1/2,3/4\}$ there are $\epsilon,\delta>0$ such that for $|q-q_0|<\epsilon$ and $1/2\le c\le1/2+\delta$, the three-feature global optimizer is the [symmetric equilateral model](EQUILATERAL-ALL-SPARSITIES.md), up to relabeling and orthogonal transformations. Thus the scalar formulas there give $P_{3,2,S}(c)$ throughout each rectangle. The five-feature value on each rectangle is $2v+P_{3,2,S}(c)$ after taking $\delta<1/\sqrt2-1/2$, by projective packing.

At the centers, the exact cap value is $q_0-3A$, with $A$ the optimized row gain of the equilateral model as defined below. The table gives the certified normalized offset brackets and approximate losses.

| $q_0$ | $\beta_*$ interval | $P_{3,2,1-q_0}(1/2)$ |
| --- | --- | ---: |
| $1/4$ | $(0.0183763729854392426962226,\ 0.0183763729854392426962228)$ | $0.02302303469182170$ |
| $1/2$ | $(0.16630493219099574399,\ 0.16630493219099574419)$ | $0.07757936243642417$ |
| $3/4$ | $(0.4755046176324755397175230,\ 0.4755046176324755397175233)$ | $0.10341609175929664$ |

The proof uses an antisymmetric rational potential on reciprocal normalized Gram entries. It compares arbitrary column lengths and both possible sign orbits.

## The first cap and compact ratios

At $c=1/2$ an optimizer has all three columns by the [strict simplex jump](SIMPLEX-JUMPS.md). The normalized Gram matrix is a regular simplex up to signs, so for squared lengths $a_i$, the magnitude of the $(i,j)$ cross coefficient divided by $a_i$ is $u_{ij}=\tfrac12\sqrt{a_j/a_i}$.

The best possible scalar own-row loss at a fixed slope $a$ is
$$
\psi_q(a)=\inf_b \mathbb E\!\left[(X-(aX+b)_+)^2\right]
=\begin{cases}
(1-a)^2v,&0\le a\le1,\\
q(a-1)^2/[3(a+1)^2],&a\ge1.
\end{cases}
$$
For $a\le1$, the prediction has variance at most $a^2v$ by the Lipschitz bound and the independent-copy formula for variance. The reverse triangle inequality for centered variables gives the lower bound, attained at $b=(1-a)q/2$. For $a\ge1$, a nonnegative offset has its best value at zero, and an offset below $-a$ shuts off the row. On $[-a,0]$ only the continuous input contributes. The [own-input integral](ATTAINMENT-AND-PLANAR-JUMPS.md#1-a-common-compact-search-domain) gives the optimal offset $-a(a-1)/(a+1)$.

Conditioning each row on the other inputs gives a lower bound $\psi_q(a_i)$ on that row. Both endpoint values of $\psi_q$ for the length bounds in the table exceed the equilateral trial loss, as the rational checks verify. The formulas are monotone away from their minimum at one. Hence all competitors with loss at most the equilateral loss have lengths and ratios in the corresponding ranges.

| $q_0$ | $a_i$ range | $u_{ij}$ range | Local $(u,v,B)$ box |
| --- | --- | --- | --- |
| $1/4$ | $(0.4,3.3)$ | $(0.17,1.45)$ | $[0.47,0.505]^2\times[0.012,0.027]$ |
| $1/2$ | $(0.13,5.4)$ | $(0.075,3.25)$ | $[0.45,0.55]^2\times[0.12,0.21]$ |
| $3/4$ | $(0.026,4.7)$ | $(0.037,6.75)$ | $[0.489,0.512]^2\times[0.466,0.488]$ |

## An upper bound on each profiled row gain

Write a row score in units of its own squared length as
$$
R=X-uY-vZ+B,\qquad
H=\mathbb E(R_+)^2,\qquad C=\mathbb E[X R_+].
$$
A negatively signed partner retains its atom at zero, and a positively signed partner is reflected by $x\mapsto1-x$, moving its atom to one. In the latter case its coefficient is added to the normalized offset $B$. The continuous parts of the two partner distributions stay uniform. For this score, allowing an independent nonnegative amplitude $a$ yields minimal row risk $q/3-C^2/H$. The gain is defined as zero when $H=0$. This relaxation also bounds the gain of a tied row.

At $u=v=1/2$ with both atoms zero, write $G=C^2/H$ and let $\beta_*$ be its maximizing offset. Define
$$
p(u)=\frac{4u^2-1}{4u^2+1},\qquad
A=G(1/2,1/2,\beta_*),\qquad
\kappa=\tfrac12\,\partial_u G(1/2,1/2,\beta_*).
$$
The certificate proves throughout the stated ratio box, for every real offset and all partner atom choices, that
$$
\frac{C^2}{H}\ \le\ T(u,v):=A+\kappa[p(u)+p(v)].
$$
The tangent coefficient is negative. Equality holds only at $u=v=1/2$ and $B=\beta_*$ with both partner atoms zero.

There are two exterior offset checks. If $B\le-3/4$, then $R_+>0$ requires $X>3/4$. Cauchy–Schwarz gives a gain at most $\mathbb E[X^2\mathbf 1_{X>3/4}]=q(1-(3/4)^3)/3$, strictly below $A+2\kappa\le T$. If $B\ge u+v$, the score is untruncated and the row gain is at most the best affine gain $\mu^2+v/(1+u^2+v^2)$, where $\mu=q/2$ and the numerator $v$ is the input variance. This follows by regressing the target on the score with a free intercept. An interval cover separately checks that $T$ strictly exceeds this upper bound. Thus the remaining offset search is contained in the interval from $-3/4$ to twice the corresponding upper ratio bound.

### Interval comparison away from equality

At the midpoint of each box in $(u,v,B)$, the script evaluates $H,C$ and their first derivatives using the conditional cube moment formula. The moment of $R_+^2$ is the alternating vertex sum of truncated powers of degree $d+2$, divided by $(d+2)!/2$ and the product of the $d$ active coefficients. Differentiating that moment in the own coefficient yields $2C$. The same formula gives the midpoint derivatives with respect to $u,v,B$, including the intercept change when an atom at one is selected. All these evaluations use outward interval arithmetic.

Let $z=(u,v,B)$ denote the midpoint, $\Delta$ a displacement in the box, and $\eta=\Delta B-\Delta u\,Y-\Delta v\,Z$ its change in score. Convexity gives $H(z+\Delta)\ge H(z)+DH(z)\Delta$. The companion upper bound is
$$
0\le C(z+\Delta)-C(z)-DC(z)\Delta\le\frac q2\,\mathbb E\eta^2 .
$$
Indeed, for fixed partners the score changes by the constant $\eta$. In the continuous own-input component the error of linearizing the positive part is supported on the interval crossing its hinge. Its unweighted integral is at most the area $\eta^2/2$ of a triangle, since the coefficient on $X$ is one. Multiplying by $0\le X\le1$ preserves this upper bound. The atom at $X=0$ contributes zero to $C$. For coordinate radii $(r_u,r_v,r_B)$, the second moment of $\eta$ is at most
$$
(r_B+r_u\,\mathbb E Y+r_v\,\mathbb E Z)^2+\operatorname{Var}(X)(r_u^2+r_v^2).
$$

Write $T=T_0+t\cdot\Delta+e_T$ with $|e_T|\le R_T$, computed by enclosing $p''$ on the coefficient box, and $h=DH(z)$, $d=DC(z)$. If $R_C$ bounds the remainder in $C$, then the linearization of $M=TH-C^2$ at $z$ has the following downward error bound:
$$
H(z)R_T+(|t\cdot\Delta|+R_T)|h\cdot\Delta|
 +2C(z)R_C+(|d\cdot\Delta|+R_C)^2.
$$
This follows by multiplying the lower bound on $H$ by the positive $T$, and squaring the nonnegative upper bound on $C$. The script subtracts this error bound and the radius-weighted absolute gradient of $M$ from $M(z)$. Every accepted nonlocal, nonaffine box has a strictly positive lower bound. The proof checks the two equal-atom cases using exchange of partners, and the distinct-atom case without ordering the magnitudes.

### Equality and the local Hessian

The local box for the all-negative row is given in the table. Its intercept $J=B-uY-vZ$ satisfies $J>-1$ and $B<\min(u,v)$, so it has fixed hinge formulas
$$
\begin{aligned}
H &= S\mathbb E(J_+)^2 + q\left[\tfrac13+\mathbb E J+\mathbb E J^2+\tfrac13\mathbb E\min(J,0)^3\right],\\
C &= q\left[\tfrac13+\tfrac12\mathbb E J-\tfrac16\mathbb E\min(J,0)^3\right],\\
\mathbb E(J_+)^j&=S^2B^j+\frac{SqB^{j+1}}{j+1}\left(\frac1u+\frac1v\right)
 +\frac{q^2 B^{j+2}}{(j+1)(j+2)uv}.
\end{aligned}
$$
The script encloses the root of $\partial_B G(1/2,1/2,B)=0$ using rational signs and verifies the interval evaluations of $A$ and $\kappa$ supplied to the outer checker. At the center $(1/2,1/2,\beta_*)$, $M=0$ and $DM=0$ since $p'(1/2)=2$ and the two magnitude derivatives of $G$ agree. Positive definiteness of the Hessian of $M$ on an interval cover of the convex local box gives strict inequality away from this point. Together with the exterior and nonlocal comparisons, this proves the row bound.

## Cancellation under tied weights and continuation in $S,c$

Tying gives $u_{ij}u_{ji}=1/4$, and the rational potential satisfies $p(u)+p(1/(4u))=0$. Summing the three row bounds therefore gives total loss at least $q-3A$. Equality forces all three rows to have negative cross coefficients and both normalized magnitudes equal to $1/2$. The equality amplitude is $a=C/H$ on each row, so the tied equilateral model attains the lower bound and is unique up to the stated symmetries at each activation anchor and $c=1/2$.

The angular check proves positive definiteness of the full loss Hessian at this model in three column norms, three normalized offsets, and two half-angle coordinates. It differentiates the analytic row formulas, then applies the chain rule with
$$
a_i=s_i^2,\qquad u_{ij}=-\cos(\theta_i-\theta_j)\,\frac{s_j}{s_i}.
$$
The first two oriented angle gaps can be described by $k=\tan((\theta_2-\theta_1)/2)$ and $\ell=\tan((\theta_3-\theta_2)/2)$, both equal to $\sqrt3$ at the center, with the third gap determined by the sum. All conditional vertex signs are strict at the center, so the objective is smooth there and stays strictly convex in a sufficiently small convex parameter neighborhood for nearby $q$. The symmetric equilateral model from the scalar profile remains a stationary point of this unconstrained local problem. Indeed, permutation symmetry makes derivatives in each common length or bias equal, and cyclic symmetry makes the three gap derivatives equal before imposing their constant sum. Its cap remains $1/2$.

By the [uniform compact search bound](ATTAINMENT-AND-PLANAR-JUMPS.md#1-a-common-compact-search-domain), any sequence of global optima for $(q,c)\to(q_0,1/2)$ with $c\ge1/2$ has subsequences converging, after rotation and relabeling, to the unique equilateral model. In particular the orientations in a neighborhood are all negative. For sufficiently small $\epsilon,\delta$, every minimizer in the stated rectangle is therefore in the strictly convex local neighborhood. Its stationary equilateral model is feasible for each $c$ in the rectangle, and strict convexity there yields the exact plateau.

## Replay

From the repository root, run `python -B NeuralNetworkResearch/MAIS-O4/verify_middle_first_cap_local.py` with SymPy and Node.js available. The default run checks all three anchors. Pass `--activation 1/4`, `--activation 1/2` or `--activation 3/4` to select one. For each anchor it checks the rational root, compact ratios, local Hessian and full angular Hessian, then invokes `verify_middle_first_cap.cjs` for the outward-interval exterior and nonlocal comparisons.
