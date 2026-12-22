# Ascent at the minimum parameter dimension and its error bounds

Take $(r,n)=(32,44),(44,56),(32,56)$ and $k=n-r$.
Use $\Pi_d$, $K_d$ and the symmetric moment cones $M_d$ of
[TRANSLATION-ORDER](TRANSLATION-ORDER.md). The spaces of tests are the **full** coefficient
spaces here. Write $e_j=X^j$ and $x^2=xx^{\mathsf T}$ when
applying a linear map on symmetric matrices. We distinguish a
conditional necessity about the sending budget from several
unconditional ways to prove the receiving budget full.

## 1. What the hypothesis of a full sending budget forces

Suppose $K_r=\Pi_r$, and let $\mathcal F$ be a semialgebraic
family of linear maps on symmetric matrices sending $M_r$ into
$M_n$. Suppose every rank-one positive test in degree $n$ is
a limit of finite sums of images of positive semidefinite matrices.
There is no order bound and **no cost bound, even for a single
test**. Then $\dim\mathcal F\ge k$. If $\dim\mathcal F=k$, the
family contains a $k$-dimensional semialgebraic subfamily of maps
$$
                           Z\longmapsto A Z A^{\mathsf T}
$$
with $A:\Pi_r\to\Pi_n$ injective. These alone give all tests in
closure, and all but a lower-dimensional set without taking
closure. Their projective $A$'s have dimension $k$. For every
such $A$ one has $A K_r\subseteq K_n$.

Indeed each map is now positive on **all** positive semidefinite
matrices. Split each input into squares and consider the set of
all nonzero square images divided by their own output trace.
Its closure is compact. It has dimension at most
$\dim\mathcal F+r$, using projective input coordinates. Every
trace-one positive matrix of rank one in the closed cone generated
by the images must be in this closure. In fact normalization of
the sums gives convex combinations, whose closed hull is the
convex hull of the compact closure. Rank-one matrices are extreme
in the trace-one positive semidefinite slice. This argument
permits unbounded coefficients and images tending to zero before
normalization. The space of pure tests has dimension $n$.

At equality new points in the closure have dimension strictly
below $n$ by semialgebraicity. For a map whose general square
image has rank greater than one, the nonzero rank-one inputs
in the projective parameter $[x]$ cost at least one dimension,
by a nonzero minor. Such maps together account for dimension
at most $n-1$. The remaining nonzero maps have a rank-one
matrix of homogeneous quadratic polynomials $B(x)=\Phi(x^2)$.

Over the real polynomial ring write a nonzero column as a
scalar times a primitive vector $v$ by dividing by the gcd of
the entries. Every other column is a polynomial multiple of
$v$ by unique factorization. Symmetry then gives
$B=c\,vv^{\mathsf T}$ with $c$ polynomial by the same argument.
All nonzero entries of $v$ have the same degree, since the
chosen column was homogeneous. A constant $v$ contributes only
one output ray for that map. Otherwise $v$ is linear and $c$
is a positive constant, using positivity. Absorb its square
root and polarize. Congruences of deficient column rank also
lose at least one dimension on their possible output directions.
This proves the subfamily assertion, including the dimension of
the projective $A$'s. A rank-one matrix belongs to $M_n$ only
if the corresponding vector belongs to $K_n$, by the same
compact convex-hull argument using $K_n$ on its unit sphere.

Thus the assumption of lower density removes both genuinely
mixed maps and vanishing-cost pathologies at the dimension
threshold. The rest of the note does **not** assume that density.

## 2. Linear families closed under translation

Let $\mathcal L\subset\operatorname{Hom}(\Pi_r,\Pi_n)$ be a
linear subspace of dimension $k+1$, every member of which sends
$K_r$ into $K_n$. Assume $\mathcal L$ is invariant under
$$
          A\longmapsto T_n(-t) A T_r(t),\qquad
                         (T_j(t)x)(X)=x(X+t).
$$
If any member uses output degree $n$, then $K_n=\Pi_n$ **without
any assumption on the sending budget**.

Here are the details. On this finite-dimensional subspace the
translation generator is nilpotent, since it is the difference
of commuting nilpotents. Its nilpotence index is at most $k+1$.
The translated linear operator is therefore a polynomial of
degree at most $k$ in $t$. An operator of this order has the
unique form
$$
                    A x=\sum_{i=0}^r P_{A,i}(X)x^{(i)}(X),
                         \qquad \deg P_{A,i}\le k .                \tag{1}
$$
For example evaluate the translated operator at zero on $X^i/i!$
and replace $t$ by $-X$. This gives $P_{A,i}$, as is seen
by Taylor expanding the argument about $X$. Conversely (1)
gives the order bound. For a single congruence the order on
matrices is exactly twice the order of its operator by taking
a square with nonzero leading vector coefficient.

An operator in (1) reaches row $n$ only if $P_{A,0}=A1$ has
degree $k$. Its translates span all of $\Pi_k$, so evaluation
on $1$ is an isomorphism $\mathcal L\to\Pi_k$. Write $A_D$
for its inverse evaluated at $D$. Joint covariance gives
$$
    A_{D(X+t)}\big(x(X+t)\big)=(A_Dx)(X+t).
$$
Evaluating at zero and using bilinearity gives an ordinary
constant coefficient expansion
$$
                 A_Dx=Dx+\sum_{i+j>0}c_{ij}D^{(i)}x^{(j)}.          \tag{2}
$$
In fact all additional terms with $j=0$ vanish by $A_D1=D$.
For $s>0$ use $D(X/s)$ and $x(X/s)$ as inputs and evaluate
the output at $sX$. Every additional term gains a factor
$s^{-i-j}$. The circuit cones are invariant under these
dilations and closed. Thus $D K_r\subset K_n$ for every real
$D\in\Pi_k$. [ROOT-WINDOWS](ROOT-WINDOWS.md) §1 now implies $K_n=\Pi_n$:
an arbitrary exact-degree target after an invertible input change, output
scaling and removal of free low terms has a factorization of
that kind with a genuinely attainable or limiting lower factor.

This also applies if the linear family is only given up to
nonzero scalar or if the preservation hypothesis holds on a
dense subset of it. A family with linear span $\mathcal L$
but confined to a proper open patch need not supply all
linear combinations, and this proof does not assert it does.

## 3. A regular exponential test without translation invariance

Here is a second **unconditional** result. Suppose a collection
of operators sending $K_r$ into $K_n$ has translation orders
at most $k$ and the following local property. A real analytic
subfamily $A_\xi$ contains $A_0$ for which

* $A_0 1=D_0\in\Pi_2$,
* the coefficients of $A_\xi 1$ at $3,\ldots,k$ have
  differential of rank $k-2$ there,
* $p=[X^k]P_{A_0,1}\ne0$ in (1).

Then $K_n=\Pi_n$. No linearity or global parametrization
of the collection is needed. The criterion applies to a general
linear family of dimension $k+1$ in the space (1), including
families not closed under translation. Indeed evaluation on
$1$ is generally invertible there and $D\mapsto[X^k]P_{A_D,1}$
does not in general vanish on $\Pi_2$. Both are open algebraic
tests, witnessed for example by $A_Dx=Dx+D(0)X^k x'$.
Only the **geometric tests** are asserted to be generic.
Preservation of the actual circuit cones is the independent
hypothesis in this implication.

To prove the criterion, fix any monic $N$ of degree $n$.
The local rank assumption gives analytic operators indexed
by small coordinates $b_3,\ldots,b_k$ with
$$
            A(b)1=D_{\le2}(b)+\sum_{j=3}^k b_j X^j,\qquad
                            A(0)=A_0 .
$$
For a real scale $t$ put
$$
 b_j=t\,d_j,\qquad
 x(X)=1+tX+\sum_{i=2}^r t^i x_i X^i .
$$
Set $x_1=1$. Require the equality
$$
                  A(b)x=t^{r+1}\lambda N\pmod{\Pi_2}.              \tag{3}
$$
There is a square system with the following analytic limiting
equations.
$$
 \begin{array}{c|c|l}
   \text{row}&\text{divide by}&\text{equation at }t=0\\ \hline
  3\le j\le k&t&d_j+[X^j]\,(A_0 X)=0\\
  k+i-1,\ 2\le i\le r&t^i&d_k x_{i-1}+ip x_i=0\\
  n&t^{r+1}&d_k x_r=\lambda .
 \end{array}                                                       \tag{4}
$$
Indeed in the first block the constant-input contribution
is exactly $td_j$. The order-$t$ derivative term is
$tP_{A_0,1}$, and the possible term $tD_0X$ is confined
to rows through three. The first block includes
the additional term $[X^2]D_0$ at row three. This has no effect on $d_k$, since $k\ge12$.
For the second block, an input of degree less than $i-1$
cannot reach that row. Degree $i-1$ contributes the leading
coefficient $td_k$ times $t^{i-1}x_{i-1}$. Degree $i$ sees
the top coefficient of $P_{A_0,1}$ multiplied by $i$ and
no contribution from the identically low $D_0$ there.
All higher input terms have an extra power of $t$.
The last block is the sole possible top degree term.

The differential of the divided system in the order displayed
is triangular with nonzero diagonal. The solution at zero has
$d_k=-p$, $x_i=1/i!$ and $\lambda=-p/r!\ne0$. Analytic inversion
gives exact solutions for all sufficiently small nonzero $t$.
The rescaled input $x(X/t)$ tends to
$$
                            E_r(X)=\sum_{i=0}^r X^i/i! .
$$
The regular real centers of §4 give $x(X/t)\in K_r$ for all
small $t$. Dilation gives $x\in K_r$. By preservation and (3),
free readouts and nonzero scaling give $N\in K_n$. This applies
to every monic $N$, proving the claim by closure.

## 4. The two sending centers

At $r=32$ the exact certificate in
[../degree32/taylor_exp/verify.py](../degree32/taylor_exp/verify.py) treats
$32!E_{32}(24X-1)/24^{32}$. Its 33-column preconditioned
derivative defect is strictly below one on the whole box,
so the real solution is regular. The full inverse theorem
allows a neighborhood of $E_{32}$.

At $r=44$ set $q=44!E_{44}(32X-1)/32^{44}$. The exact
coefficient of $X^j$ is
$$
               \frac{44!}{32^{44-j}}
               \sum_{m=j}^{44}\frac{(-1)^{m-j}}{m!}
                                                \binom mj .
$$
In particular $q$ is centered and monic.
Run [taylor44.py](taylor44.py) with the adjacent integer row [taylor44_seed.json](taylor44_seed.json)
and the real reverse derivative of [seven_cubic_reverse.py](seven_cubic_reverse.py).
The proposed row has units $10^{-16}$. Four Newton proposals
use 300-bit ball arithmetic. At the final dyadic center check
the closed box of radius $R=2^{-50}$ in maximum norm.
For the full centered map $\Phi$ of [CUBIC-LINE](CUBIC-LINE.md) the script
checks $\kappa>1/4$ and, with a fixed point preconditioner $P$,
$$
     \|P\|_\infty<2^{18},\quad
     \|P(\Phi(z_*)-q)\|_\infty<2^{-130},\quad
                  \|I-PD\Phi\|_\infty<1/4
$$
on the indicated domains. Thus $z\mapsto z-P(\Phi(z)-q)$
is a contraction into the box even after any centered target
change of size at most $2^{-72}$. Its fixed point is a genuine
regular real program. Restoring the leading coefficient and
centering translation gives a neighborhood in the entire
coefficient space. These checks use ordinary polynomial products
with their original degrees. See the [local replay](taylor-ascent-replay.txt).
The norm tests compare upper endpoints of every interval row sum.
The signs of the squared spacing and the inequivalence of the
two product marks are tested throughout the box.

## 5. A second test when the leading derivative vanishes

The following additional exclusion is independent of sending
density. It uses the existing ordinary axis theorem [ALL-LINES](ALL-LINES.md),
without requiring regularity of any new target.

Let $\mathcal L$ be a linear family of operators (1) preserving
the circuit cones. Write
$$
    B(A)=((A1)_j)_{3\le j\le k},\quad U=\ker B,\qquad
                 p(A)=[X^k]P_{A,1}.
$$
Suppose $B$ is onto. If $p$ is nonzero on $U$, §3 applies.
Suppose instead $p|_U=0$ and
$$
       A\longmapsto\big([X^{k-1}]P_{A,1},[X^k]P_{A,2}\big)
                         \quad\text{has rank two on } U .          \tag{5}
$$
Then again $K_n=\Pi_n$. For a $(k+1)$-dimensional family with
$B$ onto, the test acts on the three-dimensional kernel $U$.

To prove this, choose lifts $A_j$ of the coordinate basis in
$\mathbb R^{k-2}$, and choose $A_*(u)\in U$ affinely in $u$
giving $(1,u)$ in (5). Put
$$
    B_i=i(1+(i-1)u),\qquad C_j=p(A_j),\qquad
                  c(u)=\sum_{j=3}^{k-1} C_j[X^j]\,(A_*(u)X).
$$
The last function is affine. We will use $u$ with all $B_i$
nonzero for $1\le i\le r$. For a monic $N$ of degree $n$ set
$$
 \begin{aligned}
   A&=A_*(u)+t\sum_{j=3}^{k-1}d_j A_j-t^2 A_k,\qquad
   x=\sum_{i=0}^r t^i x_i X^i,\qquad x_0=1,\\
                Ax&=t^{r+2}\lambda N\pmod{\Pi_2}.
 \end{aligned}
$$
Dividing rows $3,\ldots,k-1$ by $t$ and putting $t=0$ gives
$$
                 d_j=-x_1[X^j]\,(A_*(u)X).
$$
In particular $d_{k-1}=-x_1$ and $\sum C_j d_j=-c(u)x_1$.
Divide row $k-2+i$ by $t^i$ for $2\le i\le r+1$.
After the preceding substitutions the leading equations are
$$
 B_i x_i-x_{i-2}-x_1(1+(i-1)c(u))x_{i-1}=0,\qquad x_{r+1}=0.       \tag{6}
$$
The final row after division by $t^{r+2}$ is $\lambda=-x_r$.
For (6), only columns $i-2,i-1,i$ can enter the leading
equations. Their relevant coefficients are $-t^2$,
$t(d_{k-1}+(i-1)\sum C_jd_j)+O(t^2)$ and $B_i+O(t)$.
Indeed $A_*(u)1\in\Pi_2$ and $p(A_*(u))=0$. Terms from derivatives
of order three or above cannot enter the third of these
coefficients. Thus the entire divided system is analytic.
In (6) the input of index $r+1$ is absent.

There is an even solution with
$$
 x_{2j}=1/\prod_{\ell=1}^j B_{2\ell},\qquad x_{2j+1}=0.
$$
The even block of the linearization is triangular and invertible.
For the odd block let $m=r/2$ and
$P_j=\prod_{\ell=1}^j B_{2\ell-1}/B_{2\ell}$, with $P_0=1$.
The only additional condition for invertibility is
$$
                     D(u):=\sum_{j=0}^m(1+2j c(u))P_j\ne0 .         \tag{7}
$$
Indeed write $\xi_i$ for an odd infinitesimal variation.
The odd equations have the recursion
$$
 B_{2j+1}\xi_{2j+1}
     =\xi_{2j-1}+\xi_1(1+2jc(u))x_{2j}\quad(1\le j\le m),
$$
with the last left hand side zero. Multiplying successively
by the product of preceding odd $B$'s gives $D(u)\xi_1=0$.

The rational function $D$ is not identically zero. At
$u=-1/2$ all $P_j$ after $P_1=1$ vanish. At $u=-1/4$ the
nonzero positive-index terms are $P_1=2/3,P_2=1$. Neither
evaluation has a zero denominator. Thus identically vanishing
$D$ would force $c(-1/2)=-1$ and $c(-1/4)=-1/2$. Affineness
would give $c(0)=0$, whereas at $u=0$ all $P_j$ are positive.
This is impossible.

Finally let $u$ approach $-1/(r-3)$ avoiding the finitely many
exclusions. In the even solution $B_{r-2}$ tends to zero,
and all other even $B$'s have nonzero limits. After division
by $x_r$ the limiting input is
$$
                   X^r-\frac{2r}{r-3}X^{r-2}.
$$
This is a regular real input by the negative axis in ALL-LINES
and a nonzero dilation. Fix a sufficiently close admissible $u$,
so the entire coefficient vector $(x_i)$ of the even solution
is in the interior of $K_r$. With this $u$ fixed the analytic
inverse theorem solves the divided system for sufficiently small
$t$, with $\lambda\ne0$ and $x(X/t)$ still in that interior.
Exactly as in §3 this proves the assertion.

## 6. General graded families at all three pairs

Here is another unconditional criterion, including cases in
which the derivative tests above do not apply. Consider
a family of bilinear operations
$$
     B_\lambda(D,x)=
          \sum_{i=0}^r\sum_{j=0}^k \lambda_j(i) x_i D_j X^{i+j},
      \qquad x\in\Pi_r,\quad D\in\Pi_k,\quad\lambda_k(r)=1 .         \tag{8}
$$
If $B_\lambda(D,K_r)\subseteq K_n$ for all $D$ and $\lambda$
is general, then $K_n=\Pi_n$. Here "general" means outside a
proper algebraic subset of the coefficient table space in (8).
It holds also on any algebraic subfamily containing the
ordinary table $\lambda_j(i)=1$ as a generality witness, in
the sense that the open tests below all hold at that table.
In particular the restrictions may include
$\deg_i\lambda_j(i)\le k-j$, $\lambda_j(0)=1$. No
equivariance under translations is required.

There is a direct application to linear families without exact
grading. Suppose a basis $A_0,\ldots,A_k$ satisfies
$\deg(A_j X^i)\le i+j$. Let the leading coefficients at
$i+j$ be the table in (8), normalized on the top entry by
rescaling $A_k$. If every linear combination of the basis
preserves the cones, then so does (8). In fact
$$
  \sum_j s^{-j}D_j \big(A_j(x(X/s))\big)(sX)
                      \ \longrightarrow\ B_\lambda(D,x)
                          \qquad(s\to+\infty).
$$
Thus it suffices that the **leading** table pass the following
tests. In a translation-order-$k$ family as in (1), those
coefficients are polynomials in $i$ of degree at most $k-j$,
by the falling-factorial coefficients of the derivatives.
Having a basis with the specified filtration is a real
restriction, independent of linear dimension. For the exactly
graded families, $p(A)$ in §5 vanishes on $U$, and the
two entries of (5) both vanish there when all $\lambda_j(0)$
are nonzero. This is a different regime from §§3 and 5.

### An odd change in one freely adjustable row

Work on monic inputs $D,x$ and consider the square coefficient
map to all $n$ monic output rows, including the row just below
the top. The following table gives the central forms used.
Each indicated center has a regular real preimage for all
tables satisfying the open tests specified below.

| $r,n$ | Central output | Symmetry order $m$ | Free perturbation | First nonzero order of $\beta(x)$ |
|---|---|---:|---|---:|
| $32,44$ | $X^{44}-1$ | 4 | $zX$ | 1 |
| $44,56$ | $X^{56}-cX$ | 11 | $z$ | 3 |
| $32,56$ | $X^{56}-1$ | 8 | $zX$ | 5 |

As before $\beta(x)$ is the third drop after centering by
translation. In the middle case $c$ is specified below from
the table $\lambda$. Nonvanishing at the listed order and
ordinary full derivative rank are open algebraic tests.

These centers suffice. At a real regular inverse the perturbation
in the fourth column of the table gives both signs of $\beta(x)$
arbitrarily close to zero since the indicated order is odd.
Fix two such opposite-sign points in a small common inverse
neighborhood. For an arbitrary monic $N$ replace the leading
monomial of the central output by $s^{-n}N(sX)$, keeping the
free lower terms and that perturbation. For large $s$ the entire
short interval is still inside the inverse neighborhood and
the opposite signs remain. At an intermediate perturbation the
real lower factor has $\beta(x)=0$, hence belongs to $K_r$ by
[THIRD-DROP](THIRD-DROP.md). Its image under (8) therefore lies in $K_n$.
Undoing the free rows, input dilation and output normalization
proves the assertion. In particular one does not need regularity
of the lower factor itself when its fifth drop vanishes.

### Real preimages and algebraic tests

For the first and third cases write $D=d(X^m)$ and $x=q(X^m)$,
with $d,q$ monic of degrees $(3,8)$ or $(3,4)$. At ordinary
multiplication the respective numbers of complex preimages
in these subspaces are
$$
                       \binom{11}3=165,\qquad \binom73=35.
$$
Indeed choose the three roots of $d$ in the square-free
degree-eleven or degree-seven product. Every solution is
regular in the restricted and full spaces, since all chosen
factors are coprime. For instance the linearized equation
$x\,\delta D+D\,\delta x=0$ first forces $D\mid\delta D$
and then $\delta x=0$.

For completeness, homogenize the coefficient vectors of $d,q$
in their own projective spaces, asking that their output be
proportional to the specified central form. Use the cross
relations even at a potential zero output. The total solution
set over the coefficient tables is closed in the product with
these projective spaces. At ordinary multiplication there
are no zero outputs and no solutions with a zero top coefficient.
Their projections are closed algebraic exceptions by projectivity.
On their complement require the restricted and full derivative
determinants to be nonzero at every solution. Similarly remove
the projection of any vanishing test of the indicated Taylor
coefficient of $\beta$ at a solution. This coefficient is rational
on the regular locus by successive differentiation of the
inverse, and the nonvanishing will be proved below at **every**
ordinary solution. Thus all exclusions are proper even on the
restricted coefficient table space. On the resulting complex
open set the counts are constant, by local inversion and
compactness of the projective spaces. The complex open set is
path connected, for instance by complex lines avoiding finitely
many bad points. The counts are odd, so each real table on this
open set admits a real inverse among the indicated solutions.

For the middle case use $D=X^{12}-X$ and
$x=\sum_{j=0}^{4} a_j X^{44-11j}$, where
$$
       a_0=1,\qquad
       a_j=\frac{\lambda_1(55-11j)}{\lambda_{12}(44-11j)}
                      a_{j-1},\quad
                         c=\lambda_1(0)a_4 .
$$
This gives the specified output directly. The denominators,
$c$, the full Jacobian and the first required Taylor coefficient
are again open tests, here at a rationally chosen preimage.
At the ordinary table $c=1$ and the two factors are coprime:
the roots of $D$ are zero and the eleventh roots of unity, while
the roots of $x$ are the other fifty-fifth roots of unity.

### Proof of the three odd orders

For $\omega^m=1$ act on a monic degree-$b$ polynomial by
$P(X)\mapsto\omega^{-b}P(\omega X)$. The monic equation is
equivariant by (8). The central input and output are fixed.
By local uniqueness of the complex inverse, the third drop,
which changes by $\omega^{-3}$, has only powers $z^j$ with
$(l-n)j\equiv-3\bmod m$ when the free perturbation has the form
$zX^l$. The smallest nonnegative possibilities are exactly
$1,3,5$ in the table. This applies for arbitrary coefficients
$\lambda$ at each of the regular preimages above.

It remains to check the first coefficients at ordinary multiplication.
Write $s_a$ for the raw power sums of the $r$ roots of the lower
factor. Then
$$
                  -3\beta=s_3-3s_1 s_2/r+2s_1^3/r^2.
$$
In the first and third cases, a root initially at $\omega$
with $\omega^n=1$ moves as $\omega u$ under the perturbation $zX$.
For $h=1-u^n$ this gives
$h=z\omega(1-h)^{1/n}$. Therefore
$$
 [z^j]u^3=-\frac{3\omega^j}{nj}
               [h^{j-1}]\,(1-h)^{(3+j)/n-1}.
$$
This is the elementary power-series inversion identity
$[z^j]f(h(z))=[H^{j-1}]f'(H)\varphi(H)^j/j$ for
$h=z\varphi(h)$. It follows by taking the residue of
$f'(h(z))h'(z)z^{-j}/j$ and substituting $H=h(z)$.
At $j=m-3$ the binomial factor is nonzero. The sum of
$\omega^{3+j}$ over the selected lower roots is $m$ times
the sum over a nonempty proper subset of the eleventh or
seventh roots of unity, respectively. This does not vanish
since a nonempty proper subset of the distinct roots of
prime order cannot sum to zero, by the prime cyclotomic
polynomial. The sums $s_1,s_2$ start in degrees at least
$m-1,m-2$ by the same symmetry, so the centered correction
does not change this coefficient.

In the middle case the lower roots at zero perturbation are
$\omega\in\mu_{55}\setminus\mu_{11}$. Under the perturbation
by $z$ write a root again as $\omega u$ and let $h=1-u^{55}$.
Then $h=(z/\omega)(1-h)^{-1/55}$. The same inversion formula
gives $[z^a]u^a=-\omega^{-a}/55$ for $a=1,2,3$.
There are no earlier terms in the corresponding sums $s_a$
by the eleventh-root symmetry. Consequently
$$
  [z^3]\,(-3\beta)=
               -\frac{44}{55}\left(1+\frac3{55}+\frac2{55^2}\right)
                 \ne0 .
$$
This completes the open tests and the proof of the three cases.

## 7. Nonlinear translation-invariant families and the leading multiplication

Assume $\mathcal A$ is any set of operators of the form (1)
sending $K_r$ into $K_n$, closed under nonzero scalar multiples
and conjugation by common translations. It need not be a linear
space. We may take its closure. Call $A1$ the constant-input
polynomial of $A$. The following three facts separate an
independent receiving criterion, a genuine error comparison and
the remaining symbol restriction.

### 7.1. A bounded part over the constants

Suppose for some $M>0$ there is a neighborhood $U$ of the
constant polynomial 1 in $\Pi_k$ such that

* every $D\in U$ is $A1$ for some $A\in\mathcal A$ of norm
  strictly less than $M$,
* no $A\in\mathcal A$ with $A1\in U$ has norm exactly $M$.

Then $K_n=\Pi_n$ without any sending hypothesis.
It is sufficient to have a neighborhood in the affine slice
of polynomials with constant entry one for the first condition.

In fact fix any real $D$ with $D(0)=1$ and take $A_s$ lifting
$D(X/s)$ in this bounded part for large $s$. For every sufficiently
small fixed real $a$, the conjugate
$T_n(sa) A_s T_r(-sa)$ has constant-input polynomial
$D(a+X/s)$. Throughout the interval from zero to $a$ this
stays in $U$ for large $s$. Thus all these conjugates have norm
less than $M$ by continuity of translation. Their evaluations
at zero on $X^i/i!$ are $P_{A_s,i}(sa)$. Interpolating at any
$k+1$ distinct fixed points in this small interval shows that
$P_{A_s,i}(sX)$ have bounded coefficients for every $i$. Therefore
$$
      (A_s(x(X/s)))(sX)=D(X)x(X)
                  +\sum_{i=1}^r s^{-i} P_{A_s,i}(sX)x^{(i)}(X)
                        \ \longrightarrow\ D(X)x(X).              \tag{9}
$$
Closure and dilation give $D K_r\subseteq K_n$ for all such
$D$, hence for every real $D$ by scaling and passage to limits.
Use ROOT-WINDOWS. No continuous choice of the initial lifts
is needed here.

The same proof works for a bounded open region in operator space
in place of a ball, provided its boundary contains no lifts over
$U$. For example, it suffices that $A\mapsto A1$ be a local
homeomorphism between a relatively open patch of the closed
family and a neighborhood of 1, at a point isolated over 1.
Indeed take a small ball about that point with no preimage of
1 on its boundary and shrink $U$ using compactness.

### 7.2. Uniform control and unrestricted error transfer

Assume instead that
$$
                    \|A\|\le C_0 \|A1\|\qquad(A\in\mathcal A).       \tag{10}
$$
For a closed cone of operators this is equivalent to there
being no nonzero member killing 1, by compactness. There is no
assumption that the constant-input polynomials cover a neighborhood.

For $s\ge1$ let $D_s=(A1)(sX)$. Then
$$
     \big\|x\longmapsto (A(x(X/s)))(sX)-D_s x\big\|
                            \le C_1 s^{-1}\|D_s\| .                 \tag{11}
$$
Indeed at $a=0,1,\ldots,k$ the translated operator of §7.1 is
bounded in norm by $C_0\|D_s(a+X/s)\|\le C_2\|D_s\|$.
The same interpolation and (9) prove the uniform estimate.
All constants are finite in the ordinary coefficient norms.

Let $\mathcal D_\infty$ consist of limits of $D_s/\|D_s\|$
with $s\to\infty$, allowing $A$ to vary. By (11),
$$
                 D K_r\subseteq K_n\qquad (D\in\mathcal D_\infty).
                                                                    \tag{12}
$$
If this set contains a relative neighborhood on the sphere
of the normalized factor $D_*$ from ROOT-WINDOWS, that theorem
again implies full receiving coverage without a sending hypothesis.

Suppose the directions $Ax$ with **unrestricted inputs**
$x\in\Pi_r$ are dense among all output directions. This holds,
for instance, if the pure congruences in this family generate
all rank-one tests even in closure. It is an independent and
explicit generation hypothesis. Then every unit receiving
direction has the form
$$
                        \frac{Dx}{\|Dx\|},\qquad
           D\in\mathcal D_\infty,\quad \|x\|=1.
$$
Indeed the dilated operator collection in (11) still has dense
directions at each fixed $s$, since input and output dilations
are invertible. Approximate the proposed test successively for
$s\to\infty$, normalize the respective inputs to unit length
and the operators by $\|D_s\|$, and pass to convergent subsequences
of those inputs and polynomials. No nonzero factor product
vanishes. This also proves the claim about pure congruences by
normalizing the positive summands as in §1, with no requirement
on $K_r$ in the pure case.

Define the independent positive constant
$c_{r,k}=\min_{\|D\|=\|x\|=1}\|Dx\|$ over degrees at most $k,r$,
respectively. For the full errors in the two ordinary spheres,
(12) gives
$$
             \boxed{\displaystyle
               \mathcal E_n\le\frac{\sqrt{k+1}}{c_{r,k}}\,
                                         \mathcal E_r .}           \tag{13}
$$
To verify this, approximate the factor $x$ by a point in $K_r$
at distance at most $\mathcal E_r$, and use
$\|D v\|\le\|D\|_1\|v\|\le\sqrt{k+1}\|v\|$. The constant even has the explicit upper bound
$$
    \sqrt{(k+1)\binom{2k}k\binom{2r}r}.
$$
Indeed put $H(f)=|f_d|\prod_{\rho:f(\rho)=0}\max(1,|\rho|)$
for a nonzero polynomial of actual degree $d$, counting roots
with multiplicity. Expansion gives $|f_i|\le\binom di H(f)$.
Also $H(f)\le\|f\|_2$. For a circle of radius $R$ avoiding all
roots, the average of $\log|f|$ there is
$\log|f_d|+\sum_\rho \log\max(R,|\rho|)$ by expanding the logarithm
of each residual factor of modulus parameter below one. Twice
this average is at most the logarithm of the mean square
$\sum_i R^{2i}|f_i|^2$. Let $R\to1$ and use multiplicativity
and $\sum_i\binom di^2=\binom{2d}d$. The comparison constant
is independent of both errors, the cost of the original
generation and $C_0$. The missing hypotheses are (10), cone
preservation and generation by the same family. Formula (13) is conditional and gives
no independent example of a preserving generating family.

### 7.3. Why a symbol neighborhood cannot be inferred just by dimension

A translation-closed semialgebraic cone of constant-input
polynomials of full dimension need not contain the above factor
window. Even the pure generation hypothesis by itself does not
force this. Here is a construction using only unrestricted real
polynomial multiplication, without claiming (12).

For degree $n$ allow every real degree-$k$ factor having a real
root. For the others let $l=k/2$ and order the imaginary parts
of their upper-half-plane roots with multiplicity as
$y_1\le\cdots\le y_l$. Choose a rational $q>1$ so that
$$
              y_2<q y_1,\qquad y_3>q y_2
$$
hold at $D_*$. Such a choice exists because the smallest
imaginary part of the prescribed roots occurs twice, and
the third smallest is strictly larger. Allow a factor precisely
when **at least one** displayed strict inequality fails.
Take nonzero scalings of the allowed polynomials, using the
closure of this family if desired. This full-dimensional cone
is semialgebraic by root parametrization, invariant under real
translation and dilation, and misses an open neighborhood of
$D_*$. Closure does not fill the excluded neighborhood since
the roots at $D_*$ are simple and nonreal. The rule is unchanged
by a negative input dilation, which interchanges the halves
and uniformly rescales all the positive imaginary parts.

If a degree-$n$ polynomial has a real root, pair real roots and
conjugates into quadratics and take $l$ of the factors including
one real pair. Otherwise order its $n/2>l$ upper imaginary parts
and try the factors on indices $1,\ldots,l$ and $2,\ldots,l+1$.
They cannot both be excluded since the second and third entries
of the whole list would have to satisfy opposite strict inequalities.
Thus the allowed factors generate every exact-degree direction
by ordinary multiplication and all directions in closure.
Only generation and the absence of this particular window have
been established. The example need not transport the circuit cones.

## 8. Quantitative small-scale tests

Drop the cone-preservation assumption but keep the actual
local analytic families and rank tests of §§3 or 5. Fix the
parameters needed in the proof, in particular the admissible
number $u$ in §5. For $\mathcal U$ take any relative neighborhood
of the base operator in the family. Define a relative defect
$$
   \delta=\sup_{\substack{A\in\mathcal U,\ x\in K_r\\
                             A\ne0,\ x\ne0}}
           \frac{\operatorname{dist}(Ax,K_n)}{\|A\|\,\|x\|}.
$$
The norms are Euclidean and the induced operator norm. Then
for a constant depending only on the fixed families, neighborhoods
and the regular input data used above,
$$
           \mathcal E_n^{(r+j)/2}\le C\,\delta,\qquad
                  j=1\text{ in §3},\quad j=2\text{ in §5}.         \tag{14}
$$
The same proof works if the supremum uses only actual sending
programs, even restricted to positive dilations of inputs in
the indicated regular source neighborhood. No bound on the
sending error is used.

Suppose the receiving error is positive. Take a unit maximizer
$p$ with $c=p_n>0$ using output sign. By [WORST-ERROR](WORST-ERROR.md) §3 and
the degree-drop estimate as in ROOT-WINDOWS §3,
$$
                c>\mathcal E_n,\qquad
                |p_{n-1}|\le 2^{66}\sqrt c .
$$
In the divided systems use $N=p/c$. Introduce independent
right-side entries $v_i$ on rows $3\le i<n$, so their new
right sides are $\lambda v_i$. Leave the top right side
equal to $\lambda$. At $t=0$ and $v=0$ the same triangular
or block-invertible derivative applies. By the implicit
function theorem, for $|t|,\|v\|_\infty\le\epsilon$ the
solutions have $|\lambda|$ bounded below by a positive
constant, the rescaled inputs in the actual regular
neighborhood, the operators in $\mathcal U$, and $\|A\|$
and $\|x\|$ bounded. All these constants precede any choice
of $p,c$ or either error.

Take $t=a\sqrt c$ with a sufficiently small fixed $a>0$.
In each case let $d_i$ denote the exponent of $t$ divided
out at row $i$. The required independent entries are
$$
                       v_i=t^{r+j-d_i} p_i/c .
$$
At row $n-1$ the exponent is exactly one, so
$|v_{n-1}|\le 2^{66}a$. At every earlier row the exponent
is at least two, giving $|v_i|\le a^2$ for $a\le1$.
Take $a$ small enough to apply the preceding uniform result.
The constructed vector is
$Ax=t^{r+j}\lambda p/c\bmod\Pi_2$. By the free low entries,
homogeneity and the definition of $\delta$,
$$
      \mathcal E_n\le C' \delta\, c\,t^{-(r+j)}
                       \le C\delta\, c^{1-(r+j)/2}.
$$
Using $c>\mathcal E_n$ proves (14). This estimate is local in
the operator and normalized input but controls the full joint
receiving error.

## 9. Scope

The small-parameter expansion proves that the *independent*
input and a regular exponential neighborhood already suffice
in §3. Thus a comparison obtained in §2, §3, §5 or §6 would
settle the receiving budget independently of any worst-error
bound for the sender. No existence of a preserving family with
these properties is assumed. In particular dimension alone
does not imply the local tests or translation-closed linearity.

The first test is a dimension bound at a full sender. Equations
(10)–(13) give an independent sufficient comparison test at either
sender status. The conditions of §7.1 are stronger locally and
force full coverage directly. Only the two centers used for the
conditional arguments have been instantiated with actual programs.
The size and regularity of the inverse in the sending space do
not certify that its image can be produced jointly at the next budget.
