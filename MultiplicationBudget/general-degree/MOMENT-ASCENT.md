# How many comparisons can transport a worst direction?

We use the [moment test](../../StructureCompetition/MOMENT-COMPARISON.md)
on all real same-degree outputs as in [TRANSLATION-ORDER](TRANSLATION-ORDER.md).
Write $r<n$ for two of the boundary degrees $32,44,56$.
The conclusions concern whole real output cones, not the strategy
labels. They also apply without any optimality assumption on the
source or the destination errors.

For $V_m=\Pi_m$ denote the monomials by $e_i$ and use $uv$
for the symmetric matrix $(uv^t+vu^t)/2$ in a matrix argument,
$u^2=uu^t$. Let $\pi$ discard output rows at degrees $0,1,2$,
acting on both axes for a matrix. Write $T_m(t)$ for translation
by $t$. Consider linear maps on symmetric matrices from $V_r$
to $V_n$ satisfying
$$
 \Phi(x^2)\succeq0\quad(x\in K_r),\qquad
 \deg_t\big(\Phi_t=\operatorname{Ad}_{T_n(-t)}
                  \Phi\operatorname{Ad}_{T_r(t)}\big)\le b.         \tag{1}
$$
We do not require positivity away from the actual source cone.
Sending $M_r$ into $M_n$ implies the positivity in (1).

**Main restrictions.**

* For $b<2r-8$, a semialgebraic family that generates all rank-one
  tests by exact sums needs dimension at least $n-r$ for full tests,
  or $n-r-3$ even if the output tests ignore the three free rows.
  The same bounds hold for approximation at bounded cost for each
  test, allowing the bound to vary with the test.
* For $b\le r-3$, even at **arbitrarily divergent** cost a fixed
  finite list cannot approximate all those tests. This includes
  orders 24 and 25 at both adjacent steps.
* Without any order bound, a finite list sending $M_r$ into $M_n$
  and generating all tests exists **if and only if the sending
  budget has a positive joint error**. A list valid for this reason
  would settle the sending budget by itself.

The dimensional lower bound means that fixing finitely many
quadratic comparisons and allowing competition only inside those
comparisons loses a resource. For neighboring budgets the necessary
dimensions at bounded cost are 12 and 9, respectively. The test
allows every computation, decomposition and choice of coefficients
to depend on the target and permits approaches from infinity.

## 1. Why a small-rank sum cannot be manufactured by cancellation

For a single input $x$ put $A=\Phi(x^2)$ and
$\kappa=2(r-3)-b$. Then
$$
                   \operatorname{Ad}_{T_n(t)} A
                             \succeq-O(t^{-\kappa}) I               \tag{2}
$$
as $t\to+\infty$. This is immediate for $\deg x<r$, by
[degree drop](BOUNDARY-AXES.md). Otherwise take $u\in\Pi_r$
with sufficiently large $|u_r|$. With $\epsilon=t^{-(r-3)}$,
the two polynomials $x\pm\epsilon T_r(-t)u$ both belong to
$K_r$ eventually. Indeed modulo $\Pi_2$ they tend to
$x\pm(-1)^{r-3}\binom r3u_r e_3$, interior points by
[the cubic tails](ALL-LINES.md). Translate the images of both
squares by $t$ and average. The correction is
$\epsilon^2\Phi_{-t}(u^2)$, proving (2).

Every statement also applies to the projected output
$\Psi=\pi\Phi$ by identifying the quotient with $\Pi_{n-3}$
by the third derivative. This is an invertible fixed change of
coordinates there and commutes with translations.

Apply [the translated matrix theorem](../../StructureCompetition/TRANSLATED-MATRICES.md)
to any sum of these matrices, first splitting all positive
semidefinite inputs into squares. If the result has rank $l$ with
$4l-2<\kappa$, every summand is positive semidefinite and supported
on the range of the sum. In particular a single rank-one test
cannot be assembled by balancing indefinite terms against one
another for $b<2r-8$.

This applies to optimal contact covariances too. At orders 24 and
25 the rank limits are 8 at $32\to44$ and 14 at $44\to56$.
For the former, one seven-product terminal space modulo $\Pi_2$
has dimension at most six. For the latter, any two eight-product
terminal spaces together modulo $\Pi_2$ have dimension at most
fourteen. Thus even these multi-output tests have the support
restriction, including for limiting spaces. It does not demand
that the individual constituents be obtained from one history.

## 2. Parameter dimensions

For an exact expression of a nonzero $pp^t$ in this range, one
nonzero summand $\Phi(x^2)$ already lies on its ray.
The family of such rays has dimension at most $\dim\mathcal F+r$
for a semialgebraic family $\mathcal F$ of maps: restrict to
rank-one values and use projective input coordinates. The two
target projective dimensions are $n$ and $n-3$. This proves the
bounds for exact sums. If three source entries are also quotiented
out, replace $r$ in this count by $r-3$.

For bounded-cost approximation first normalize each nonzero map
to norm one and use trace-one inputs, absorbing scale in a
nonnegative coefficient. The sum of coefficients is bounded by
the cost of [moment comparison (4)](../../StructureCompetition/MOMENT-COMPARISON.md).
The closure of the normalized maps is compact of dimension at most
$\dim\mathcal F$. It still satisfies (1). A convex combination
in fixed finite dimension takes boundedly many points, allowing
zero to make up unused mass. Pass to a subsequence to obtain an
exact expression with the closed family. This also shows that
for an insufficient family dimension a nonempty **open set** of
directions fails the bounded-cost test, since even the closure
of the semialgebraic set of possible pure directions has smaller
dimension.

## 3. Arbitrary cost for a finite list

Let $b\le r-3$. We prove that for any finite list the cone
$\sum_i\Psi_i(\operatorname{PSD})$ is closed. If $\Psi(x^2)=0$
with $\deg x=r$, use the two signs in §1 before averaging.
Writing $T$ for the induced translation in the receiving space,
one gets for every fixed test vector $v$
$$
 2|v^t \operatorname{Ad}_{T(t)}
               \Psi(x\,T_r(-t)u)v|
         \le \epsilon\,v^t\pi\Phi_{-t}(u^2)v .
$$
The polynomial on the left inside the absolute value is bounded.
It is constant, and the same holds for all $u$ by linearity and
the open set of choices in §1. Thus the linear map
$B_x(u)=\Psi(xu)$ intertwines translations:
$B_x(T_r(t)u)=\operatorname{Ad}_{T(t)}B_x(u)$.
It kills $x$, so it kills all translates of $x$. They span
$\Pi_r$ since the derivatives have all degrees $0,\ldots,r$.
This includes the endpoint $b=r-3$.

For $\deg x<r$, positivity on the lower hyperplane and
$\Psi(x^2)=0$ kill all mixed terms with other elements of the
hyperplane. Both signs of $x+\epsilon e_r$ are attainable for
small nonzero $\epsilon$ by [BOUNDARY-AXES](BOUNDARY-AXES.md)
and [ALL-LINES](ALL-LINES.md). Hence also $\Psi(x e_r)=0$.
The same proofs apply to full matrices by omitting $\pi$.

Consequently every input with zero square image is in the
linear radical of its map. Compress each input to the orthogonal
complement of this radical without changing its image.
No sum on these compressed spaces with total input trace one can
vanish. Indeed (2) and the rank-zero part of the translated
matrix theorem would force each square image separately to
vanish. If the compressed spaces are not all zero the images
at total trace one form a compact set avoiding zero, by finiteness
of the list. Thus convergent image sums have bounded compressed
inputs. This proves closedness and the unbounded-cost assertion.

## 4. Leading symbol at the critical orders 24 and 25

For the adjacent pairs $n=r+12$ this observation applies map by map
even in an infinite pool. Use
full spaces, assume (1) with $b\le25$, and note that each two-term
coordinate plane lies in $K_r$ by the axis theorem. The support estimate of
[TRANSLATION-ORDER §2](TRANSLATION-ORDER.md) applied at $e_i$ (with
the degree $i$ in place of the maximum input degree) gives support through $i+12$ for $\Phi(e_i^2)$.
If $i\le l$, then $\Phi(e_i e_l)$ is supported on index pairs
with one index at most $i+12$ and the other at most $l+12$,
by testing the two-term plane. In detail the block strictly above
$i+12$ has vanishing mixed term by positivity for both signs.
Rows beyond $l+12$ vanish by positivity and their zero diagonal.

Conjugate by the dilations $X\mapsto sX$ on the output and
$X\mapsto X/s$ on the input and multiply by $s^{-24}$. The limit
as $s\to+\infty$ sends $e_i e_l$ to $C_{il}e_{i+12}e_{l+12}$.
It retains the translation order bound and positivity on $K_r$.
In particular the matrix $C$ is positive semidefinite by applying
this limit to the square of $(X+1)^r\in K_r$, whose entries are
all nonzero. Write $C$ as a Gram matrix. The limit is a sum of
maps $\operatorname{Ad}_{A_\alpha}$ with
$A_\alpha e_i=\lambda_{\alpha i} e_{i+12}$.
Each $T_n(-t)A_\alpha T_r(t)$ has order at most 12 by testing
the conjugated sum on squares and reading output diagonal
entries, which are sums of squares. For $l>0$ the coefficient
of $t^{l+12}$ on the constant output row at $e_l$ must vanish:
$$
            \sum_{i=0}^l \binom li (-1)^{i+12}\lambda_{\alpha i}=0 .
$$
Thus all positive forward differences at zero vanish, so each
$\lambda_{\alpha i}$ is constant in $i$. The limiting map is
$c\,\operatorname{Ad}_{X^{12}}$ for $c\ge0$, using multiplication
by $X^{12}$ in this notation. The case $c=0$ means the original
map misses the entire top output row by the support bound.

If the original map sends $M_r$ into $M_n$, the limit does too
by invariance under nonzero dilation and closedness of the receiving
cone. Consequently any map using the top row at these orders
would force $(X+t)^{12}K_r\subset K_n$ for every real $t$,
by translation and the rank-one test for moment cones.

## 5. The unrestricted finite-family test already decides the sender

For any $b$ large enough to leave all maps unrestricted, a fixed
finite list satisfying
$\Phi_i(M_r)\subseteq M_n$ can generate all rank-one tests,
even in closure and even only in the receiving quotient, **exactly
when $\mathcal E_r>0$**.

If $\mathcal E_r=0$, every $\Phi_i$ is positive on the full
positive semidefinite cone. The proof of closedness in §3 then
works without any order assumption. Vanishing of a square
image kills its mixed terms simply by positivity for both
signs of every variation. No sum can vanish except termwise.
The dimension obstruction in §2 now follows immediately from
positivity of every summand.

Conversely if the sending cone has a gap, there is an indefinite
form $Q$ nonnegative on $K_r$ by the strict quadratic separation
in [TRANSLATION-ORDER §1](TRANSLATION-ORDER.md). One may take it
to kill $\Pi_2$ by the free readouts. Choose finitely many
$w_i\in K_n$ whose $w_i^2$ span the receiving symmetric matrices.
Such a basis exists by the two-term planes in the same section.
Take
$$
                    \Phi_i(Z)=\langle Q,Z\rangle w_i^2 .
$$
These maps preserve the actual moment cones. On positive
semidefinite inputs the scalar in this formula takes every real
value since $Q$ is indefinite. The sums therefore generate every
symmetric matrix, including all tests. Their orders are at most
$2(r-3)+2n$ by expansion in the translation parameter.
This construction **uses** a strict gap witness. It is not a
comparison constant obtained before knowing a gap.

In particular an unrestricted search for a finite list in
ascent cannot save the work of excluding a zero error at the
sender. For the strategy of proving zero-error transmission
while allowing a full sender, a genuinely varying family or a
different operation is essential. In the case of two full cones
the full-test dimension lower bound in §2 is sharp: multiplication
by any monic degree-$n-r$ polynomial supplies an $(n-r)$-dimensional
family, and real factorization covers the pure tests. This last
example is conditional and for the actual unknown cones the
[localized product theorem](ROOT-WINDOWS.md) tests the missing
assumption.

## 6. Independent checks and scope

An independent route to the low-order obstruction first split
each image into its high coefficient block and its complement.
The simultaneous bound (2) and the antidiagonal argument of
[the general theorem](../../StructureCompetition/TRANSLATED-MATRICES.md)
give the larger range above. The finite-list argument treats
zero images before compactifying the positive inputs. A varying
family with unbounded comparison cost may have new limit rays,
so the parameter lower bound in §2 does not follow for it.

These conclusions rule out certain comparisons. In particular
the full sender assumption in §5 has not been used to infer
fullness of the receiving cone, and neither local convexity
inequality is claimed.
