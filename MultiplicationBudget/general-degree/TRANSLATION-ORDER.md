# A translation obstruction for comparisons of the full joint errors

Let $K_r\subset\Pi_r$ be the full same-degree Euclidean closure at
$(m,r)=(6,32),(7,44),(8,56)$. Put $\mathcal E_r=E(m,r)$ and
define $M_r$ to be the closed cone spanned by $pp^t$, $p\in K_r$,
in ordinary coefficients. All histories are included, with unlimited
intermediate degrees subject only to the gate budget. We use the
[second-moment comparison theorem](../../StructureCompetition/MOMENT-COMPARISON.md).

**Why compare these cones?** If a family of linear maps $\Phi$ sends
$M_r$ into $M_n$ and its action on the full positive semidefinite
cone generates the rank-one tests in the sense of (4) of that theorem,
then, for independent cost bound $C\ge1$,
$$
 \boxed{\displaystyle
 \frac{\mathcal E_n^2}{1-\mathcal E_n^2}
     \le C\frac{\mathcal E_r^2}{1-\mathcal E_r^2},
 \qquad \mathcal E_n\le\sqrt C\,\mathcal E_r .}                      \tag{1}
$$
The bound below $1/2$ on squared errors follows from
[WORST-ERROR](WORST-ERROR.md). Polynomial deterioration gives a
Hölder inequality by (6) of the same comparison. The source and
destination errors refer to different dimensions. The trigger is
a representation of **test matrices**, not a choice of one real
inverse at two budgets.

This would prove the respective implications of
[TYPICAL-COST §3](TYPICAL-COST.md). The following **unconditional**
result limits such a proof. Write $T_r(t)p(X)=p(X+t)$ and
$\operatorname{Ad}_A Z=AZA^t$. Define the translation order of a
nonzero $\Phi$ to be the polynomial degree in $t$ of
$$
   \Phi_t=\operatorname{Ad}_{T_n(-t)}\circ\Phi\circ
                       \operatorname{Ad}_{T_r(t)} .               \tag{2}
$$
Exact commutation with translations is order zero. We permit
arbitrary linear maps with $\Phi(M_r)\subseteq M_n$, even when
they take some positive semidefinite matrices outside the positive
semidefinite cone. In particular every actual input may use
**different** output histories, limiting spaces and mixtures.

| Desired comparison | Orders ruled out for a nontrivial transfer |
|---|---:|
| $\mathcal E_{44}\lesssim\mathcal E_{32}^\alpha$ | $0,\ldots,23$ |
| $\mathcal E_{32}\lesssim\mathcal E_{44}^\alpha$ | $0,\ldots,23$ |
| $\mathcal E_{56}\lesssim\mathcal E_{44}^\alpha$ | $0,\ldots,23$ |

In ascent these maps miss even a matrix supported at the top
degree. In descent they map **all** positive semidefinite inputs
into the receiving moment cone after orthogonal removal of
the three free low entries. Thus a family of them satisfying the generation test
would already give $K_n=\Pi_n$ without any hypothesis on $K_r$.
Neither obstruction depends on a choice of error ratio, normal
branch, or shared prefix.

## 1. Three facts about the actual circuit cones

Write $e_j=X^j$. At each budget we have the following properties.

* $\Pi_{r-1}\subset K_r$ by the [degree-drop theorem](BOUNDARY-AXES.md).
* Every plane $\langle e_r,e_j\rangle$, $0\le j<r$, lies in
  $K_r$ by [all the axes](ALL-LINES.md), degree drop for $j=r-1$,
  and free low readouts.
* For each degree-$r$ polynomial $p$, $p+tX^3$ is in $K_r$ for
  all sufficiently large $|t|$. Centering changes the added cubic
  only by low terms. Apply [ALL-LINES](ALL-LINES.md) and undo
  the changes.

In particular the matrices from $K_r$ linearly span all symmetric
matrices by polarization. A further consequence is useful even
without covariance. If $Q$ is nonnegative on $K_r$ and indefinite,
it has exactly one negative eigenvalue since it is positive
semidefinite on $\Pi_{r-1}$. Its kernel is contained in $\Pi_2$.
Indeed any radical vector of degree $r$ would let one reduce all
tests to the hyperplane. A vector of degree $j$ with $5\le j<r$
or $j=3$ gives attainable tails along its lines after centering,
so no strict negative value could persist along it. For degree
four the cubic coefficient after centering can vanish at just
one center. Choose a strict negative test with another center,
possible by openness. Then the same tail contradiction applies.
In particular every indefinite witness has rank at least $r-2$.
This tests the **entire** negative cone, not just the nearest
directions of a proposed worst point.

Consequently for any linear map $A:\Pi_r\to\Pi_n$ with
$\dim\ker A>3$ we have
$$
                   A(K_r)\subset K_n\ \Longrightarrow\
                         A(\Pi_r)\subset K_n .                     \tag{3}
$$
If some $A x$ were missing, a strict quadratic witness there
would pull back to an indefinite form with radical containing
$\ker A$. Such a witness is $h^2I-pp^t$ with $p$ the normalized
missing direction and $h$ its largest scalar product with a unit
member of $K_n$. It is strictly negative on $A x$ and nonnegative
on $K_n$. A negative semidefinite nonzero pullback is impossible
by spanning. This proves (3), in particular for **every** linear
descent even when the center is allowed to move freely.

## 2. Translation order theorem

Let $b$ be the order in (2), and $j=\lfloor b/2\rfloor$.

**Ascent.** Every image matrix is supported on the rows and
columns of degrees $\le r+j$. For $x\in K_r$ the matrix
$M=\Phi(xx^t)$ is positive semidefinite, and
$$
 \operatorname{Ad}_{T_n(-t)}M
         =\Phi_t\big((T_r(-t)x)(T_r(-t)x)^t\big).
$$
Every entry on the right has degree at most $b+2r$ in $t$.
Writing $M=\sum_l p_l p_l^t$, the constant-by-constant entry on
the left is $\sum_l p_l(-t)^2$. Thus each $p_l$ has degree at
most $r+j$. Extend by linear spanning. This proves the ascent
obstruction for arbitrary sums, mixtures and limits.

**Descent.** Put $a=r-n-j$. If $a>0$, then
$$
        \Phi(xv^t+vx^t)=0\qquad
                 (x\in\Pi_r,\ v\in\Pi_{a-1}).                     \tag{4}
$$
For any fixed real $z$, use the evaluation column
$b_z=(1,z,\ldots,z^n)^t$ and the scalar quadratic form
$M_z(x)=b_z^t\Phi(xx^t)b_z$. By (2),
$$
 M_z(T_r(t)x)=b_{z+t}^t\Phi_t(xx^t)b_{z+t}
$$
has degree at most $2n+b$. On $\Pi_{r-1}$ the form is positive
semidefinite. Evaluating on $(X+t)^{r-1}$ and writing it as a
sum of squares of linear forms shows that they all kill
$e_0,\ldots,e_{a-2}$. Indeed the first monomial on which a
linear form is nonzero gives its highest power of $t$. The two-term
planes in §1 force the missing pairings of these monomials with
$e_r$ to vanish as well.

Now evaluate on $(X+t)^r$. At power $2(r-a+1)>2n+b$ the
only remaining coefficient is
$\binom{r}{a-1}^2 M_z(e_{a-1})$. Thus this too vanishes.
Positivity on the hyperplane and on the plane with $e_r$ gives
the same vanishing of pairings. For $v\in\Pi_{a-1}$ the matrix
$\Phi(vv^t)$ is positive semidefinite and all its evaluations
are zero, so it vanishes by spanning of the $b_z$. Polarizing
on the hyperplane, and separately on each plane
$\langle e_i,e_r\rangle$ with $i<a$, gives (4): the mixed
coefficient of a positive semidefinite matrix pencil with a
zero constant term must be zero when both signs are allowed.

If $a\ge4$, (4) kills the entire $X^3$ direction. For any input
of exact degree $r$ choose the cubic shift in §1. Its rank-one
matrix has exactly the same image under $\Phi$ as the unshifted
one. All lower-degree inputs were already in $K_r$. This proves
$\Phi(\operatorname{PSD}(\Pi_r))\subset M_n$ if
$b<2(r-n-3)$. Dualizing, $\Phi^*Q$ is then positive semidefinite
for every $Q$ nonnegative on $K_n$, so even the strongest
multi-contact quadratic witness cannot propagate through it.

### The stronger cutoff from free readouts

For the comparison one should work in the receiving quotient
$\Pi_n/\Pi_2$. Identify it isometrically with the coefficients
of degrees three through $n$ and write $\pi$ for projection.
Every available direction is freely adjustable in $\Pi_2$,
so $K_n=\pi^{-1}(\pi K_n)$ and $\pi K_n$ is closed.
The error in that quotient is **exactly** $\mathcal E_n$:
distance ignores the three entries and any nonzero error is
maximized with them set to zero.

The preceding proof for descent works with evaluation of the
third derivative at $z$ in place of evaluation at $z$. Those
rows span the dual of the quotient. Now the degree bound becomes
$2(n-3)+b$, since
$(T_n(t)p)'''(z)=p'''(z+t)$ has degree at most $n-3$ in $t$.
Thus (4) holds for $\operatorname{Ad}_{\pi}\Phi$ with
$a=r-n+3-j$. Whenever $b<2(r-n)$ this kills $X^3$.
In particular for the entire range through 23 in the table,
$$
      \operatorname{Ad}_{\pi}\Phi(\operatorname{PSD}(\Pi_r))
                  \subseteq M_{\pi K_n}.                         \tag{5}
$$
Any full generation test would give every rank-one matrix in
the closed cone on the right, proving full coverage independently
of $\mathcal E_r$. This argument does not assume that the
unprojected image of an arbitrary positive semidefinite input
is itself positive semidefinite.

In dual terms every witness $Q$ of the receiving quotient pulls
back to a positive semidefinite matrix. In particular a worst
direction $p$ of positive error can use
$Q=\pi^t\pi-pp^t/(1-\mathcal E_n^2)$ on the full space.
These conclusions hold map by map, so no choice of sums or
limiting measures subject to the order restriction can change
them.

## 3. Equivariance and the cutoffs

A bounded family of maps closed under the translations in (2)
consists of order-zero maps: a bounded vector of polynomials
on the real line is constant. In particular finite switching
of equivariant choices does not evade the obstruction. Even a
uniformly bounded infinite pool has this restriction if all
its translated rules must stay inside the pool. There is no
assumption that a generally useful family would have this property.

The degree estimates in §2 cannot be improved using only positivity.
In ascent take $A x=X^{n-r}x$, so $\operatorname{Ad}_A$ has order
$2(n-r)$ and uses the top row. In descent, $r-n>3$, put
$$
       A=\prod_{i=n+1}^{r-3}(X\partial_X-i)\ \partial_X^3 .
$$
The product kills all degrees above $n$ after differentiation,
and $A(X^3)\ne0$. Conjugation replaces $X\partial_X$ by
$(X-t)\partial_X$, so $\operatorname{Ad}_A$ has order
$2(r-n-3)$ and does see the cubic in the full space.
For the quotient multiply that operator on the left by $X^3$
and use the product from $i=n-2$ to $r-3$ instead. It now
has output degree at most $n$, sends $X^3$ to a nonzero
multiple of $X^3$ and gives order $2(r-n)$ on second moments.
These are positive operators.
They are not claimed to preserve the circuit cones. In particular
(3) still applies to deterministic descent.

**Status.** The quantitative transfer theorem gives a sufficient
criterion, and the order theorem rules out a whole class of
certificates for it. No admissible family achieving (4) of the
comparison theorem has yet been constructed for any of the three
directions. A proof may use higher-order correlations, unbounded
translated families, or operations outside this model. No implication
between the three gap bits is assumed or proved by this obstruction.

## 4. Quantitative residual and audit

For ascent of order below $2(n-r)$, even the best nuclear
approximation of $e_ne_n^t$ by sums in the test has error at
least one by its top entry. For descent of order below $2(r-n)$,
the worst approximation error to the projected sums is at least
$\mathcal E_n^2/(1-\mathcal E_n^2)$ by (5) and
[the exact moment distance](../../StructureCompetition/MOMENT-COMPARISON.md).
This lower bound is sharp if all admissible maps of the indicated
orders are allowed **provided their images generate the entire
projected receiving cone**. No such generation is assumed.

Independent checking reproduced the degree bound in (2),
the binomial-plane extension of the radical by one row and
the normalized dual estimate. Repeating the test on third
derivatives improves the full-space descent threshold of 18
to 24 on the error-relevant quotient. These are classical
proofs. No numerical optimization of an unknown error enters.
