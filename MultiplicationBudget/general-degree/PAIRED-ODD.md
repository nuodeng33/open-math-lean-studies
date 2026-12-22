# All four simultaneous odd profiles in the six-product comparison

For the real six-product charts at degree 32 use the 27 active rows and $G_\omega$ of [THIRD-DROP-32](THIRD-DROP-32.md). Here $j$ denotes the **drop** from degree 32. Write $y_j$ for the ordinary coefficient in degree $32-j$, including $y_3=[X^{29}]Y$. To use binomial coordinates $x_j$ as in [GAP-RIGIDITY](GAP-RIGIDITY.md), set $y_j=\binom{32}{j}x_j$.

**Theorem.** For each $(d,h)=(5,9),(7,15),(9,21),(11,27)$, take any $a\in\mathbb R$ and $c\ne0$. Suppose a sequence of centered monic degree-32 polynomials satisfies
$$
 0\ne y_3\longrightarrow0,\qquad
 y_j\longrightarrow0\quad(j=2,4,\ldots,26),\qquad
 y_j/y_3\longrightarrow a\,\mathbf 1_{j=d}+c\,\mathbf 1_{j=h}
                \quad(j=5,7,\ldots,29).                            \tag{1}
$$
All sufficiently late members are **interior points** of the full six-product closure. No sequence in the closed gap has these limits. This covers both signs at each higher single drop and every mixed profile on those pairs. Section 5 treats all other single drops. These particular pairs are exactly the equal-exponent cases in the [finite-choice theorem](FINITE-GAP-CYCLES.md). The four omitted readouts are arbitrary.

## 1. What is verified

For $\ell=3,5,7,9$ put $d=\ell+2$, $h=3\ell$. In each case there are four real analytic arcs $z(t)$ for $0\le t\le1$, each in one polynomial chart A, B or C. At every point of an arc the only possibly nonzero active entries of $G_0$ are
$$
           (G_0)_3=b t,\qquad
           (G_0)_d=g(t),\qquad (G_0)_h=1 .                         \tag{2}
$$
The subscript convention is by drop throughout this note. The four choices give all combinations of $\operatorname{sgn} b$ and $\operatorname{sgn}g(0)$, with $g(0)g(1)<0$. Each arc fixes a specified input coordinate in place of output row $d$. The Jacobian of that modified square system is invertible along the entire arc. We will only need membership in the closure so a guard need not stay nonzero along an arc.

At $\ell=3,7$ only two arcs are needed to supply four. At
$\omega=0$ apply the real diagonal substitution in
[SIGNED-SCALES §1](SIGNED-SCALES.md) with drop three,
$\lambda=-1$, $c=-1$. This multiplies an odd output of drop
$j$ by $-(-1)^{(j-3)/2}$. Thus $b$ changes sign and both
$g(t)$ and 1 at $d,h$ are unchanged. Apply the corresponding
diagonal signs also to the inputs, changing the prescribed
input value by its sign. The modified Jacobian remains invertible.
This is a real polynomial identity on the limiting maps.

## 2. Transfer from a compact arc

Choose the arc with $\operatorname{sgn} b=\operatorname{sgn} c$. If $a\ne0$, choose $\operatorname{sgn}g(0)=\operatorname{sgn}(ab)$. If $a=0$ either sign works. For $0<t\le1$ let
$$
    s(t)=(bct)^{-1/(h-3)}>0,\qquad
    \tau=\frac{y_3s(t)^3}{bt},\qquad \omega=\tau^2 .
$$
Apply the ordinary dilation $s(t)^{32}Y(X/s(t))$ and divide every odd active row by $\tau$. On each compact interval $[t_0,1]$ with $t_0>0$ the transformed active values converge uniformly. The limiting values are zero except
$$
                bt,\qquad a b t\,(bct)^{-1/3},\qquad 1            \tag{3}
$$
at the three indicated drops. Here $h-3=3(d-3)$ is essential. Also $\omega\to0$ uniformly there.

The middle value in (3) tends to zero as $t\downarrow0$. Choose $t_0>0$ small. Subtracting that value from $g(t)$ gives strictly opposite signs at $t_0$ and 1 by the choice of signs. Solve the modified system of §1 on $[t_0,1]$ with the same fixed input coordinate, the small $\omega$, and the actual transformed targets except at $d$. The parameterized implicit function theorem gives a continuous solution uniformly near the original arc for every sufficiently late member of (1). To see the uniformity, use the inverse of the modified Jacobian at $z(t)$ as preconditioner. Compactness gives a common small radius and contraction bound on moving balls about $z(t)$, with the small displacements of the centers of their images controlled by the uniform perturbation. The two strict signs persist in the missing row, so the intermediate value theorem gives all the active equalities for some $t$.

Since $\tau\ne0$, undo the odd scaling of the output by multiplying odd-weight input coordinates by $\tau$. This gives the original six-product polynomial formula. Even if a guard vanishes at the crossing, the resulting parameter lies in the closure of the parameters with all guards nonzero. These guards are nonzero polynomials on the real coordinate space, and the chart output is polynomial. Thus the required point belongs to the actual closed image after restoring the free readouts and undoing the ordinary dilation. The same reasoning applies to every sufficiently small perturbation of this polynomial, since the contraction and the two endpoint signs are strict and the third entry is nonzero. This proves interior, also after allowing leading normalization and translation.

## 3. Finite interval proof of §1

The accompanying files are [paired_odd.py](paired_odd.py), [paired-odd-seeds.txt](paired-odd-seeds.txt) and [paired-odd-replay.txt](paired-odd-replay.txt). Run the Python script with python-flint and assertions enabled. No other file is imported from the project. It builds the three actual polynomial maps before collecting their first odd variations. In each output monomial retain terms with exactly zero odd factors on even rows and one odd factor on odd rows. This gives $G_0$ by definition.

In each seed line the first fields are $\ell$, chart, the zero-based input index replacing row $d$, its fixed value, $b$ and the sign of $g(0)$. The last 27 fields are just a proposed starting vector. The fixed value, $b$ and the proposal use units of $10^{-14}$. The recorded run gives the following counts of accepted intervals, in sign order $(\operatorname{sgn} b,\operatorname{sgn}g(0))$.

| $\ell$ | $(-,-)$ | $(-,+)$ | $(+,-)$ | $(+,+)$ |
|---|---:|---:|---:|---:|
| 3 | 18 | by symmetry | by symmetry | 3 |
| 5 | 8 | 1 | 2 | 1 |
| 7 | by symmetry | by symmetry | 24 | 5 |
| 9 | 5 | 2 | 5 | 1 |

Here are details of the uniform verification. In each dyadic subinterval parameterized by $q\in[-1,1]$ write $F$ for the modified polynomial chart and $Y(q)$ for the corresponding right side in (2), with row $d$ replaced by the fixed input value. Propose an input polynomial $p(q)$ of degree at most 20 and a matrix polynomial $M(q)$ of degree at most 20. The Taylor recursions used to propose them need no accuracy assumption. The checker evaluates the **full** residual and Jacobian polynomials afresh with 256-bit Arb balls.

For a scalar polynomial the sum of the absolute values of its coefficients bounds the uniform norm. Let $e$ be the maximum of these sums over the coordinates of $F(p)-Y$. Put $B=\sum_j\|M_j\|_\infty$ in the matrix maximum-row-sum norm. For $J(q)=DF(p(q))$, bound $\|I-M(q)J(q)\|_\infty$ by $D$ using the sum of the matrix norms of coefficients through degree 20, followed by the tail bound
$$
       \sum_{j=0}^{20}\|M_j\|_\infty
              \left\|\sum_{k>20-j}|J_k|\right\|_\infty .
$$
Absolute values inside the sum are entrywise. The radius is $r=2^{-48}$. For $m$ the maximum coefficient sum of the coordinates of $p$, plus $r$, a Lipschitz bound on $DF$ throughout the moving boxes is
$$
 L=\max_i\sum_{|\nu|\ge2}|[z^\nu]F_i|\,|\nu|(|\nu|-1)m^{|\nu|-2}.
$$
The test on each interval is
$$
                 B e < r/8,\qquad D+B L r<1/2 .
$$
Thus $z\mapsto z-M(q)(F(z)-Y(q))$ is a contraction on the closed radius-$r$ ball about $p(q)$, with its unique fixed point at distance less than $r/4$ from the center. The modified Jacobian and $M(q)$ are both invertible there by the same derivative bound. The implicit function theorem makes the solution analytic through the endpoints. The two adjacent predictors at a shared endpoint differ by less than $r/2$ in maximum norm, so the roots agree by uniqueness. The omitted row at both ends of the full path has the certified strict signs, and the guards at 1 are tested on the whole corresponding box. This proves §1.

## 4. Independent proof on the full intervals

[The second checker](paired_odd_direct.py) uses the same starting
data, 240-bit balls and no imports from the first checker.
It builds the maps with sparse polynomial coefficients in $X$
and omits odd times odd terms during multiplication. The
derivative is propagated along that computation. In a prototype
the coefficient on $H$ in the A half-difference was missing.
A mismatch in a direct Jacobian check identified the missing
term. The final program uses $N=z_{20}T+z_{21}H+z_{22}X^4+
z_{23}X^2+z_{24}X$ and recomputes the entire system.

On each proposed subinterval take polynomial predictors $p(q)$
and $M(q)$ by interpolation at 18 cosine nodes, retaining
dyadic midpoints of coefficients. Numerical agreement at
these nodes is never used as verification. In the maximum
norm the actual tests, for $r=2^{-32}$, are
$$
 \|M(q)(F(p(q))-Y(q))\|<r/4,\qquad
 \|I-M(q)DF(p(q)+v)\|<1/4
       \quad (-1\le q\le1,\ \|v\|\le r).
$$
These follow by full polynomial arithmetic, adding separate
radius-$r$ balls to the constant coefficients and bounding each
polynomial by its absolute coefficient sum. The solution
therefore stays within $r/3$ of each predictor. Neighboring
predictors at the shared endpoint both differ from a common
proposal by less than $r/4$. Hence the root for one is within
$r/3+r/2<r$ of the other center and the roots agree by uniqueness.
Endpoint sign tests on the tubes finish the proof. See
[the independent replay](paired-odd-direct-replay.txt).
The two calculations use 75 and 49 pieces, respectively.
Neither extrapolates from a finite list of sampled slopes.

## 5. All single signs

Let the limits in (1) instead have just one nonzero odd ratio
at any $j=5,7,\ldots,29$. Its magnitude can be changed freely
by a positive input dilation. At $j=9,15,21,27$ put $a=0$
in this theorem. At the other $j\equiv1\bmod4$ the original
one-sign certificates of GAP-RIGIDITY suffice. Indeed the
same diagonal substitution applied at $\omega=0$ reverses
the ratio while keeping a regular inverse. At $j=7$ use
[SEVENTH-DROP](SEVENTH-DROP.md). The three outstanding indices
are $11,19,23$. The [extra data](orbit-extra-seeds.txt) and
[sign checker](orbit_signs.py) verify the other sign and
recheck the original sign by both of the full-rank certificates
in GAP-RIGIDITY §6. See [the replay](orbit-signs-replay.txt).

Thus (1) also holds with $c=0$ and $a\ne0$. The zero vector
of limiting odd ratios is **not** a consequence of this argument.
That case includes ordinary weighted contractions of arbitrary
targets with nonzero third drop. No missing region is discarded
by imposing any bound on program coefficients.
