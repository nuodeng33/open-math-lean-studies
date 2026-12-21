# Three reusable dimension losses and two odd degrees

Work in the [real MF-25 model](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-functions-and-stability/MF-25/README.md), with coefficient approximation at the exact target degree. The two tests have different outcomes.

* The nine-product image in degree 71 contains a nonempty real open set. No nonzero polynomial identity on its 72 coefficients can exclude this degree.
* A nonzero rational polynomial identity holds on the ten-product image in degree 89. Combined with [the obstruction from degree 90 onward](KHAN-SIEVE.md), this gives $d_{\rm alg}(10)\le88$ and $d(10)\le88$.

The calculations are finite. [Reproduction log](odd-replay.txt). Run [odd_frontier.py](odd_frontier.py) with Python 3.9 or newer and assertions enabled. No external packages are needed. The optional [interpolation check](odd_interpolate.py) uses python-flint.

## 1. An open set at degree 71

Each occurrence of $[L]$ denotes a linear combination with fresh independent coefficients of the ordered list $L$. The first three products supply $X^2$ and the two vectors
$$
 Q=X^4+tX^3,\qquad R=X^8+2tX^7+aX^6+bX^5+cX^3 .
$$
All four parameters are free. Indeed form $Q=X^2(X^2+tX)$. Choose $u+w=a-t^2,\ u-w=1$ and set
$$
 s=b-t(u+w),\qquad z=c+t(uw+ts)-ws,\qquad v=s-z .
$$
The third product supplies $R$ by
$$
 (Q+uX^2+vX)(Q+wX^2+zX)-(uw+ts)Q-vzX^2 .
$$
This is the real normalization used in [SEVEN-FLAG](SEVEN-FLAG.md).

With $L_0=(X,X^2,Q,R)$ compute
$$
 \begin{aligned}
 H&=(R+[(X,X^2,Q)])X,\\
 B&=(H+[L_0])(H+[L_0]),\\
 C&=(H+[L_0])(H+[L_0])-B .
 \end{aligned}
$$
Set $L_1=(L_0,H,C)$, appending to the list. Compute
$$
 \begin{aligned}
 D&=(B+[L_1])(B+[L_1]),\\
 E&=(B+[L_1])(B+[L_1])-D .
 \end{aligned}
$$
Finally set $L_2=(L_1,B)$, compute
$$
 G=(D+[(L_2,E)])(E+[L_2])
$$
and read out $[(1,L_2,D,E,G)]$. Since $H,B,D$ are monic of degrees $9,18,36$, respectively, $C,E$ have degree at most 17 and 35 respectively. Thus the whole family has degree at most 71. The output is a polynomial in the 73 independent scalars, counted as $4+3+16+24+15+11$.

Use seed $s_0=7,\ s_{i+1}=(97s_i+23)\bmod1009$, taking consecutive parameters $(s_{i+1}\bmod7)-3$, starting with $t,a,b,c$ and then proceeding down the displays from left to right. The output coefficient at 71 is 59 modulo 101. Forward product differentiation gives rank 72 modulo 101. Therefore the corresponding real integer point has exact degree 71 and a nonzero maximal minor. Fixing the unused coordinate, the real inverse function theorem gives the claimed open set. This makes no assertion of Euclidean density.

An independent check evaluates the physical third gate and interpolates all 73 derivatives. The degrees in the parameters are bounded by 1 for $Q,R$, 2 for $H$, 4 for $B,C$, 10 for $D,E$, 21 for $G$ and 22 for the output. For a polynomial $f$ of degree at most 22 over $\mathbb F_{101}$,
$$
 f'(0)=\sum_{j=1}^{22}(-1)^{j+1}\binom{22}{j}
                           \frac{f(j)-f(0)}j
$$
by Lagrange interpolation. This gives the same rank and leading residue.

## 2. Recording a program

For the upper bound use the independent-output argument of [ROBUST-GROWTH §1](ROBUST-GROWTH.md) and the monic coordinates of [KHAN-SIEVE](KHAN-SIEVE.md). If there is no rational polynomial identity on all degree-$r$ outputs, one obtains a program in characteristic zero with $r+1$ algebraically independent output coefficients. A nonzero identity excludes real density. We use the following estimates on this field point.

After $k$ irredundant products let $V$ be the current span and $D$ its decreasing list of pivot degrees, including 1 and 0. A basis of monic polynomials in these distinct degrees is called a recorded basis. At the next gate use two monic factors of positive degrees $a\ge b$, dropping their constant coordinates. This changes the product only by a nonzero scaling and an element of $V$. Let $z$ be the new pivot and $h_D(d)=\#\{v\in D:v>d\}$. The cost at this gate is at most $2k-\ell$ additional scalars for the recorded span. All counts can equally be read as transcendence-degree bounds, so an algebraic choice from finitely many possibilities costs zero.

Here are the baseline lower bounds on $\ell$, used by taking their maximum.

* For $A,B$ equal to $a,b$ in either order put
  $$
    C(A,B)=\{A+v: v\in D,\ 0<v<B,\ A+v>z,\ A+v\notin D\}.
  $$
  We may use $h_D(a)+h_D(b)+\max(|C(a,b)|,|C(b,a)|)$. The first two terms account for the zero coordinates above the factor degrees. The others follow by reducing the product in decreasing degree at every missing coefficient above $z$, as explained further in §3.
* Recording just the reduced new vector gives $\ell\ge2k-z+\#\{v\in D:v<z\}$. Its leading coefficient is one and every old pivot coordinate is zero.
* At the third gate, if degree 8 occurs, the seventh coefficient is forced by twice the cubic coefficient of the old monic quartic. Thus at most three new coefficients are needed and $\ell\ge1$.

After $m$ gates with cumulative loss $e$, the basis costs at most $m(m-1)-e$ scalars. The final readout needs at most $m+2-\#\{d\in D:d>r\}$. Necessary conditions for independence are
$$
        r\in D,\qquad e+\#\{d\in D:d>r\}\le m^2+1-r.             \tag{1}
$$
At any prefix the left-hand count of losses and high pivots cannot decrease.

## 3. Two improvements at a single cancellation

**Union of missing degrees.** In the first bound in §2 one can replace the maximum by
$$
                         |C(a,b)\cup C(b,a)|.
$$
At each such degree choose one of the corresponding coordinates in the two factors. A coordinate of the first factor at pivot $u<a$ enters for the first time, reading downwards, at $u+b$, with coefficient one. The analogous statement holds for a coordinate in the second factor. Distinct chosen degrees therefore use distinct coordinates. All coordinates first appearing higher up have already been determined or were recorded freely. If both lists have a new coordinate at the same degree, record one freely. The upper reduction multipliers are already known. At the missing degree the reduced coefficient must vanish, so the selected coordinate is recovered linearly. This argument remains valid with arbitrarily many alternations between the two lists.

**Sum and product at a repeated leading degree.** Suppose the old list begins
$$
                 2a,\ a,\ h,\ g,\ldots ,
$$
the factor degrees are both $a$, and
$$
                       2h>\max(z,a+g).
$$
Then $\ell\ge h_D(a)+h_D(a)+2=4$, writing $h_D(a)$ for the count in §2. Indeed write the monic factors as $A+uH+L,\ A+vH+M$, with $A,H$ the recorded monic vectors of degrees $a,h$ and the two lower terms of degrees at most $g$. The monic product above $\max(z,a+g)$ agrees with the recorded degree-$2a$ vector. In these rows it also agrees with
$$
                       A^2+(u+v)AH+uvH^2 .
$$
The rows $a+h$ and $2h$ thus determine $u+v$ and then $uv$. Both coordinates are algebraic over the old field. No condition on the existence of real roots of the resulting quadratic is used. This bound and the union bound are combined by maximum. For instance a repeated pair of degree 24 producing 41 after pivots $48,24,22,12,\ldots$ forces the sum at degree 46 and the product at degree 44.

## 4. Parallel products and the high part of a matrix

Cut the circuit after $i$ gates. Suppose all factors of the remaining $j=m-i$ gates are in $V=V_i$, regardless of their given coordinate expressions in the subsequent spaces. One sufficient test is that every new pivot in this last block exceeds $A=\max D$, and all factor degrees are at most $A$. Indeed every element of degree at most $A$ remains in the original space of the cut.

Write $n=i+1$ for the number of positive pivots and $q=\min(2j,n)$. Modulo $V$, the output is the image of a symmetric matrix on the $n$ positive basis vectors, of rank at most $q$. Each product gives one symmetrized outer product of rank at most two. Over the reals the stronger sign restriction in [TWO-PRODUCT-ELIMINATION](TWO-PRODUCT-ELIMINATION.md) is possible, but the rank bound alone works over any field of characteristic zero.

Put $f(n,q)=qn-q(q-1)/2$. The matrix costs at most $f(n,q)$ scalars. Indeed a symmetric matrix of rank $p\le q$ has a nonsingular principal submatrix of order $p$. Choose basis vectors whose images span the quotient by the radical. Their Gram matrix is nonsingular. Recording the corresponding rows, accounting for symmetry, determines the rest by the Schur complement, at cost $f(n,p)\le f(n,q)$.

Assume now $A\le r<2A$, and let $H$ be the second highest pivot at the cut. Define
$$
         l=1+\#\{v\in D:0<v<A,\ A+v>\max(2H,r)\}.
$$
The first row of the matrix, indexed by $A$, has at least these $l$ prescribed zeros. The diagonal coefficient must vanish at $2A$. In decreasing order, all further degrees $A+v>\max(2H,r)$ can arise only from the first row. Higher first-row coefficients having vanished, the new off-diagonal coefficient has multiplier two and must vanish as well.

Consequently the matrix cost can be reduced to
$$
                         f(n,q)-\min(l,q).                     \tag{2}
$$
If the whole first row is zero, use $f(n-1,\min(q,n-1))=f(n,q)-q$. Otherwise choose a nonzero off-diagonal entry of that row. Its principal two-by-two block is nonsingular since the first diagonal entry is zero. The two corresponding rows cost at most $2n-1-l$. The Schur complement costs at most $f(n-2,q-2)$, giving $f(n,q)-l$. Here the nonzero-row case requires $q\ge2$.

If the cost to the cut is $i(i-1)-e_i$, add $n+1$ readout coordinates from $V$ and the matrix bound, with (2) when available. A result below $r+1$ is impossible. This argument replaces **all** accounting after the cut, without adding any loss twice.

## 5. Exhaustion at ten products

For $m=10,r=89$ a shorter program cannot carry independent output coefficients, since $9^2+2<90$. Thus we may require ten irredundant increases of dimension. Test the two input degrees at every step from the positive pivots of the current space. If $a+b$ is new it is the new pivot. Otherwise allow all missing smaller positive pivots, with the following further tests from [SEVEN-FLAG](SEVEN-FLAG.md).

* If the exact pair $a,b$ already produced $a+b$, subtract that earlier monic product. The difference has degree at most $\max(a+b',b+a')$, where primes mean the immediately smaller old pivots. This bounds the new pivot.
* In that case, if $a=b$ is the second largest pivot and $z>\max(a,2a')$, require $z-a\in D$. The difference above $2a'$ comes from the common monic degree-$a$ vector times a lower vector. The only old direction above $a$ was the already canceled top product.

Prune prefixes violating (1)'s budget, or with current maximum times $2^{m-k}$ below $r$. At the last step require $z\le r$, since an added pivot above $r$ cannot change the output below or at $r$, making that gate unnecessary. If $r$ is already present, **retain** all admissible lower pivots. If $r$ is absent, require $z=r$. Also, if the penultimate gate created the current maximum above $r$ and the last degree sum is strictly smaller than this maximum, delete the history. In this case the final factors cannot use the penultimate direction, and its readout coefficient would be zero.

With just the baseline losses in §2 and these tests, the prefix counts at lengths 0 through 9 are
$$
         1,1,2,9,71,322,2093,11849,46535,108778.
$$
They include 348 prefixes where degree 89 is already available. There are 75 complete histories. Applying the union bound removes one, adding the sum-and-product alternative removes 25 more, and the parallel test removes the remaining 49. The parallel test uses only baseline costs for its prefix. Neither the growth estimates nor the last-pair savings of KHAN-SIEVE are required. There is no independent-output history, proving the rational obstruction.

The same script repeats the test directly for every $90\le r\le101$.
For 90 the baseline leaves 37 complete histories. Five fail the
sum-and-product test, and 32 fail the parallel test. For 91 through
101 there are no complete histories even before these improvements.
For $r\ge102$, the elementary normalized bound $r+1\le m^2+2=102$
already fails. Thus the entire ten-product upper bound of 88 is also
obtained without the growth pruning in KHAN-SIEVE.
