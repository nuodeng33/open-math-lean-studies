# O8 — persistent balanced rays with multiple training ties

A classification for every integer \(L\ge4\). It uses only the
training geometry and the diversity weights. The final section gives
an application to recurrent masks with eventually fixed readout sign.
The accompanying [exact verifier](verify_o8_persistent_classification.py)
uses Python integers throughout.

## 1. Statement and conventions

Use the absolute inputs \(x_{pc}=(1,p,c)\),
\(0\le p\le L,\ 1\le c\le L,\ p\ne c\), labels
\(y_{pc}=\operatorname{sgn}(c-p)\) and weights
\(\omega_{pc}=(1-\varepsilon)\mathbf1_{\{c=L\}}/L+\varepsilon/L^2\).
For nonzero \(u\) set
\[
 H_\varepsilon(u)=\sum_{p,c}\omega_{pc} y_{pc}[u\cdot x_{pc}]_+ .
\]
Call its positive ray **persistent** if this vanishes for every
\(0<\varepsilon\le1\). Equivalently it vanishes at two distinct
diversities, by affinity. A tie is a training gate with value zero.
We classify the rays with at least two distinct ties and at least one
strictly positive training gate. The latter restriction excludes
supporting faces and fully inactive cones. Persistence refers to
balance as the diversity changes, without assuming that a trajectory
reaches the ray.

**Theorem 1.** Each such ray has a unique primitive representative
\[
                         (b,-r,-(r+d))
\]
with \(b,r,d\) positive integers and \(\gcd(r,d)=1\).
There are three infinite families and nineteen additional rows.
All allowed lengths in each row are included.

| \(d\) | \(r\) | \(b\) | length \(L\) |
|---:|---|---|---|
| 1 | any \(r\ge1\) | \(6r^2+5r+1\) | \(6r+2\) |
| 2 | odd \(r\ge1\) | \(3r^2+5r+2\) | \(3r+2\) |
| 3 | \(r\ge1,\ 3\nmid r\) | \(2r^2+5r+2\) | every \(L\ge2r+3\) |

| \(d\) | \(r\) | \(b\) | length \(L\) |
|---:|---:|---:|---:|
| 1 | 2 | 37 | 13 |
| 2 | 5 | 105 | 16 |
| 3 | 1 | 16 | 4 |
| 3 | 5 | 87 | 11 |
| 3 | 5 | 88 | 11 |
| 3 | 7 | 141 | 15 |
| 3 | 10 | 257 | 21 |
| 3 | 26 | 1497 | 52 |
| 4 | 9 | 169 | \(\ge17\) |
| 4 | 11 | 239 | \(\ge20\) |
| 4 | 15 | 429 | 23 |
| 4 | 31 | 1610 | 47 |
| 4 | 179 | 48980 | 268 |
| 4 | 1169 | 2055709 | 1753 |
| 4 | 1171 | 2062739 | 1756 |
| 5 | 314 | 119894 | 378 |
| 5 | 416 | 209759 | 500 |
| 5 | 589 | 419284 | 706 |
| 5 | 1709 | 3513380 | 2051 |

Every row has both signs among its ties, and at most four ties.
In particular the persistent rays at lengths 5 and 6 are precisely
the ones treated in [the length-five and length-six argument](L56-PERSISTENT-RAYS.md).
At fixed \(L\), the number of these rays is \(L/3+O(1)\) as
\(L\to\infty\). The third family contributes the integers
\(r\le(L-3)/2\) not divisible by three, and all other contributions
are bounded in number.

## 2. Direction and a first finite reduction

Write a general representative as \((b,a,g)\). Persistence requires
that every gate on \(c=L\) be nonpositive, since these labels are
positive. It also requires balance with all weights equal.

First \(g<a\). Indeed when \(g\ge a\), for \(1\le p<c\)
the preactivation of \((p,c)\) exceeds that of \((c,p)\) by
\((g-a)(c-p)\), and the extra \(p=0\) terms are nonnegative after
rectification. For \(g>a\) any strict activation makes the sum
strictly positive. For \(g=a\), balance requires all \(p=0\) gates
off. If \(a\le0\) this precludes any strict activation, and if
\(a>0\) the top point \((L-1,L)\) maximizes \(p+c\), giving the
same contradiction.

Next \(a<0\). Pair each off-top positive \((p,c)\) with the negative
\((c+1,p+1)\), a bijection. The negative preactivation minus the
positive one is
\[
                      2a+(c-p-1)(a-g).
\]
For \(a>0\) the signed sum is strictly negative by liveness.
For \(a=0\) all differences are nonnegative. The gate at
\((0,1)\) is positive because \(g<0\) and some gate is positive.
The pair \((0,2),(3,1)\) then gives a strictly negative contribution.
Thus \(g<a<0\).

Two distinct ties give an integer normal by the cross product.
After primitive normalization put \(a=-r,\ g=-t,\ t=r+d\).
Any common divisor of \(r,t\) divides \(b\) by the tie equation,
so \(\gcd(r,d)=1\). The two tied positions differ by a nonzero
multiple of \(t\), and the two coin coordinates by a nonzero
multiple of \(r\). Therefore, with \(n=\lfloor b/t\rfloor\),
\[
                 t\le L,\qquad r+1\le n\le L,\qquad b\le tL .
                                                               \tag{1}
\]
Conversely for such parameters the top row is off, \((0,1)\)
is strictly active, and persistence is exactly the integer equation
\[
 D_L(b)=\sum_{p,c} \operatorname{sgn}(c-p)[b-rp-tc]_+=0. \tag{2}
\]
We suppress the fixed \(r,d\) in \(D_L\). For each integer \(b\)
let
\[
 L_{\min}=\max(4,t,\lceil b/t\rceil),\qquad
 L_{\rm cap}=\max(L_{\min},\lfloor(b-t)/r\rfloor).
\]
For \(L\ge L_{\min}\), increasing \(L\) can add only negative
strict activations. Indeed all new coin rows are off, and all
added active positions exceed \(n\). Thus \(D_L(b)\) is
nonincreasing in \(L\). No new activation or tie is possible
beyond \(L_{\rm cap}\), since a nonnegative gate requires
\(p\le (b-t)/r\). It suffices to test lengths through this cap
and treat a row at the cap as valid at every greater length.

## 3. Sums on the lines \(p+c=s\)

On line \(s\) the preactivation is \(b-rs-dc\).
For \(1\le s\le n\) the full line \(c=1,\ldots,s\) is nonnegative.
We include \(p=c\) with sign zero in sums only.
The sums of the signs and of the signed coin coordinates on a full
line are \(1\) and \(\lfloor(s+1)^2/4\rfloor\), respectively.
The full lines contribute
\[
 D_{\rm full}=nb-\frac{rn(n+1)}2-dS(n),\qquad
 S(n)=\frac{2n^3+9n^2+10n+3(n\bmod2)}{24}.              \tag{3}
\]
The formula for \(S\) follows by summing the even and odd lines.

For each remaining line \(s>n\), the extra \(p=0\) point, if
present, is off. All other positions occur in mirror pairs, and
the negative member has the larger preactivation. Its advantage
after rectification lies between zero and \(d(s-2c)\) for
\(c<s/2\). The total contribution of the line lies in
\([-ds^2/4,0]\).

For the exact evaluation put
\(P(A)=\sum_{c\ge1}[A-dc]_+\), given for integer \(A\) by
\(mA-dm(m+1)/2\) with \(m=\max(0,\lfloor A/d\rfloor)\).
Let \(a_s=b-rs\), \(u_s=\max(0,s-L-1)\), and
\(z_s=a_s-d\lfloor s/2\rfloor\).
The remaining line contributes
\[
 -P(a_s-du_s)+2P(z_s)+\mathbf1_{\{s\ {\rm even}\}}[z_s]_+ .
                                                               \tag{4}
\]
Start by assigning negative sign to every allowed \(c\ge1+u_s\),
then add twice the sum over \(c>s/2\) and restore the diagonal
to zero. The upper cutoffs \(c\le s,L\) need no extra terms
since \(b<t s\) and \(b\le tL\). If \(s>2L\) all three terms
vanish. Only \(s<b/r\) need be considered.

### Bounds on the indices

Since \(b<t(n+1)\) and
\(S(n)\ge n(n+1)(2n+7)/24\), a zero of (2) satisfies
\[
               n<6r/d+17/2.                             \tag{5}
\]
Indeed \(D_{\rm full}\ge0\), and using the strict upper bound on
\(b\) in (3) gives (5). For \(r\ge60\) this forces \(d\le6\),
since \(n\ge r+1\). For \(r<60\) it suffices to take
\(t\le\max(2r,82)\). To see this, the negative inputs
\(c=1,\ p=2,\ldots,t\) alone have total rectified magnitude
\[
 (t-1)t(x-1)-r\big(t(t+1)/2-1\big)
 \ \ge\ (t-2)(t-1)(x-1)/2,\qquad x=b/t .
\]
Here \(x-1\ge r\) ensures all are nonnegative. The displayed
inequality follows also by replacing \(r\) by \(x-1\) in the
subtracted term and summing \(t-p\). The positive magnitude is
at most
\[
 t\sum_{c=1}^n c(x-c)
 \le t(x-1)(n+1)(n+2)/6,
\]
by \((x-c)/(x-1)\le(n+1-c)/n\).
Consequently \(3(t-2)(t-1)\le t(n+1)(n+2)\), which implies
\(3(t-3)<(n+1)(n+2)\).
When \(d\ge r\), (5) gives \(n\le14\), yielding \(t\le82\).
When \(d<r\) the claimed cutoff is automatic.

For \(r\ge60\), (5) gives
\[
 (b-rn)/r <7+(19/2)d/r<8 .
\]
There are at most seven remaining lines. Formula (3), \(n\ge61\)
and \(r/(dn)\le1\) yield
\(D_{\rm full}\ge dn^2(6r/d-n)/12\).
The seven lines together contribute at least
\(-7d(n+7)^2/4\), so at any zero
\[
                     n\ge 6r/d-27.                      \tag{6}
\]

## 4. Monotonicity in the intercept

Fix \(r,d,L\) with \(r/d\ge60\), and write \(a=r/d\).
Extend (2) to a piecewise-linear function of real \(b\).
We claim it is strictly decreasing throughout the search interval
\[
 b\le tL,\qquad n=\lfloor b/t\rfloor\ge r+1,\qquad
                 6a-27\le n<6a+17/2 .                   \tag{7}
\]
It suffices to bound slopes away from breakpoints. Write
\(n=6a+e,\ b=tn+rf\), so \(0\le f<1+1/a\).
The full lines contribute slope \(n\). The remaining lines each
have nonpositive slope by the same mirror pairing. Use just the
first six of these lines, \(s=n+j,\ 1\le j\le6\).

On this line an active coin coordinate satisfies
\(c<R_j=n+a(f-j)\), where \(R_j<s\).
Without the \(p\le L\) cutoff the contributing coin coordinates
form a prefix \(1,\ldots,m\) of \(1,\ldots,s-1\) (possibly empty).
Its signed count is at most \(-\min(m,s-m)+1\), by counting below
and above the diagonal. Also
\(\min(m,s-m)\ge\min(R_j,s-R_j)-1\), including \(R_j\le0\).
Imposing \(p\le L\) can remove at most \(j-1\) positions.
Since \(s-R_j=j+a(j-f)\),
\[
 \min(R_j,s-R_j)\ge
 a\min(6+f-j,j-f)+\min(e,0).
\]
The sum of these last six minima in \(f\) alone is 9 for
\(0\le f\le1\), and \(9-2(f-1)\) for \(1<f<1+1/a\).
Thus
\[
 D_L'(b)\le n-9a+2-6\min(e,0)+12+15
          \le -3a+164<0 .
\]
Continuity across the breakpoints proves the claim.

## 5. Finite search and exact reduction of the infinite tail

### Small parameters

For \(1\le r<400\), the bounds of Sections 2–3 make the problem
finite. In the verifier, `small_parameters` enumerates the allowed
\(t,n\), and all integer intercepts \(tn\le b<t(n+1)\).
It tests the length interval of Section 2, discarding a whole
interval when its endpoint signs preclude a zero. In the range
\(r\ge60d\) it instead loops over the possible lengths and uses
(7) to binary search the allowed intercept interval for each length.
The upper endpoint for lengths can be taken from the largest tested
intercept since \(L_{\rm cap}\) is nondecreasing in \(b\).
Only a zero with at least two distinct off-diagonal ties is accepted.
The test at \(L_{\rm cap}\) represents all lengths above it too.

The exact output contains 879 rows. Of these, 865 are the three
claimed families restricted to \(r<400\), and 14 are additional
rows. The verifier checks equality of the output with the listed
sets, including which rows continue in \(L\).

### Large parameters

For \(r\ge400\) we have \(1\le d\le6\) and (7) holds throughout
the required interval. Define
\[
 n_0=\lfloor6r/d\rfloor-1,\qquad b_0=\lfloor6r^2/d\rfloor+5r.
\]
For \(0\le k\le40\), \(b=b_0+k\) has \(\lfloor b/t\rfloor=n_0\).
Indeed, setting \(f=\{6r/d\}\), \(g=\{6r^2/d\}\),
\[
 b-tn_0=fr+d(1+f)+k-g,\qquad 0\le f\le4/5.
\]
This lies in \([0,t)\), and is strictly positive.
It suffices to consider \(L=n_0+j,\ 1\le j\le7\), with \(j=7\)
also representing all larger lengths for this range of \(b\).
The bounds \(p\le(b-t)/r,\ c\le n_0\) already ensure this last
claim, including positions that are ties.

We now justify the finite-difference verification. For each
\(d\in\{1,\ldots,6\}\) choose all
\(400\le r_0<400+2d^2\) coprime to \(d\), and put
\(r=r_0+2d^2 z,\ z=0,1,\ldots\). Both \(f,g\) above are fixed
on the progression. For fixed \(j,k\) the expression
\[
                  D_{n_0+j}(b_0+k)                       \tag{8}
\]
is a polynomial of degree at most three in \(z\). The full part
(3) has that property because \(n_0\) is affine of fixed parity
and \(b_0\) is quadratic. For a remaining line \(s=n_0+i\),
\[
 a_s=(6+f-i)r+k-g .
\]
Only \(1\le i\le6\) can contribute, since already at \(i=7\)
this is negative. The two arguments of \(P\) in (4) are affine
in \(r\) with slopes \(6+f-i\) and \(3+f-i\), respectively.
Their constant terms in \(r\) have absolute value below 70,
using \(i\le6,\ j\ge1,\ d\le6,\ k\le40\) and the fixed parity.
Each nonzero slope has absolute value at least \(1/5\).
Thus each argument has a fixed sign or is identically zero.
Each changes by a multiple of \(d\) per step of the progression,
since \(n_0\) changes by \(12d\). Its nonnegative floored quotient
is affine, so (4) is at most quadratic. This proves the degree
bound on (8).

The verifier computes the first four values of every such polynomial.
In all 28,126 cases the three forward differences are equal.
The degree bound proves that each expression is exactly affine for
the whole progression. For \(k=0\) the initial value is positive
and the slope nonnegative. For \(k=40\) the initial value is negative
and the slope nonpositive.

To see that this window suffices, first fix \(L\ge n_0+1\).
Both endpoints are allowed by the top bound. The entire interval
between any proposed zero and these endpoints obeys (7) provided
\(n_0\ge r+1\). In that case strict decrease leaves only
\(b_0<b<b_0+40\). If \(n_0<r+1\), the only possibility here is
\(d=6\), with \(n_0=r-1\). In that case use the same slope proof
on the enlarged interval down to \(n=r-1\) when \(L\ge r+1\).
The proof of Section 4 only used \(n\le L\), \(a\ge60\) and the
displayed range of \(e\), all still valid. Every allowed \(b\)
would exceed \(b_0+40\), giving negative balance. Thus \(d=6\)
has no multiple-tie solution in this range. If \(L\le n_0\),
a proposed zero has \(b\le tL<b_0\) and \(n\ge r+1\).
Increasing the length to \(n_0+1\) gives
\(D_L(b)\ge D_{n_0+1}(b)>D_{n_0+1}(b_0)>0\), again impossible.

### The affine zero tests

For every progression with nonzero slope, the only possible integer
zero is obtained by exact division of the negative initial value by
the slope. Check nonnegativity and the actual ties there. Five
additional rows pass this test, exactly the rows with \(r\ge400\)
of the second table. None persists to larger lengths.

The 138 identically zero progressions are shown below, grouping
residues modulo \(d\). The code checks every lifted residue modulo
\(2d^2\) separately.

| \(d\) | \(r\bmod d\) | \(j\) | \(k\) |
|---:|---|---|---:|
| 1 | 0 | 3 | 1 |
| 2 | 1 | 3 | 2 |
| 3 | 1 or 2 | 3 | 3 |
| 3 | 1 or 2 | 4 through 7 | 2 |
| 6 | 1 or 5 | 3 | 6 |
| 6 | 5 | 4 through 7 | 4 |

The two \(d=6\) rows have already been excluded by the length
of the coin-coordinate interval. For \(d=3,j=3,k=3\), ties have
\(c=1+ir,\ p=2r+4-(r+3)i\). The first position exceeds \(L\),
the next is diagonal, and further positions are negative.

The remaining rows give the three families. The full lists of
training ties, in increasing \(c\), are
\[
\begin{array}{c|l}
 d & (p,c)\\ \hline
 1 & (5r+3,r+1),\ (4r+2,2r+1),\ (2r,4r+1),\ (r-1,5r+1)\\
 2 & (2r+2,r+1),\ (r,2r+1)\\
 3,\ r\equiv1\bmod3 &
 ((5r+10)/3,(r+2)/3),\ ((2r+1)/3,(4r+2)/3)\\
 3,\ r\equiv2\bmod3 &
 ((4r+7)/3,(2r+2)/3),\ ((r-2)/3,(5r+2)/3).
\end{array}
\]
These follow by solving \(dc\equiv b\bmod r\), recovering
\(p=(b-(r+d)c)/r\), and imposing the grid and off-diagonal
conditions. They also apply to the small members. This proves
Theorem 1.

## 6. Angles of the masked gradients

Let \(J\) be the strict active set at a listed ray and \(\mathcal T\)
its ties. For each subset \(I\subseteq\mathcal T\) form
\[
 G_I=\sum_{x_{pc}\in J\cup I} w_{pc}\,y_{pc} x_{pc},\qquad
 w_{pc}=
 \begin{cases}
  1&c<L,\\
  1+L(1-\varepsilon)/\varepsilon&c=L .
 \end{cases}
\]
These are the limiting masked gradients at zero logits in units
\(\varepsilon/(2L^2)\). We include every subset even when the
associated gate signs cannot be simultaneously realized.

**Theorem 2.** For every ray of Theorem 1 and any two subsets
\(I,I'\), one has \(G_I\cdot G_{I'}>0\).
For unit relative weights (\(\varepsilon=1\)), each tied negative
input has strictly negative inner product with every \(G_I\).
Each tied positive input has strictly positive inner product with
every \(G_I\), with exactly the nine exceptions in the next table.
The \(L\)-ranges agree with the classification in Section 1.

The first two entries in each value column are the minimum and
maximum over all subsets. The final two entries are the value with
the displayed tie off and on, respectively, when all other tied
positives are on and all tied negatives are off.

| \(d,r,b\) | \(L\) | positive tie \((p,c)\) | min, max | off, on |
|---|---|---|---|---|
| \(1,1,12\) | 8 | \(2,5\) | \(-88,28\) | \(-2,28\) |
| \(1,2,35\) | 14 | \(4,9\) | \(-98,270\) | \(172,270\) |
| \(1,2,37\) | 13 | \(5,9\) | \(-128,294\) | \(187,294\) |
| \(2,1,10\) | 5 | \(1,3\) | \(-22,0\) | \(-11,0\) |
| \(2,3,44\) | 11 | \(3,7\) | \(-115,-3\) | \(-62,-3\) |
| \(2,5,105\) | 16 | \(7,10\) | \(-679,-229\) | \(-379,-229\) |
| \(3,1,9\) | \(\ge5\) | \(1,2\) | \(-18,-4\) | \(-10,-4\) |
| \(3,4,54\) | \(\ge11\) | \(3,6\) | \(-179,-90\) | \(-136,-90\) |
| \(3,7,135\) | \(\ge17\) | \(5,10\) | \(-148,84\) | \(-42,84\) |

The only tied top inputs are \(x_{0,4}\) on \((16,-1,-4)\)
at length 4 and \(x_{0,11}\) on \((88,-5,-8)\) at length 11.
Both are positive and have strictly positive inner product with
every unit-weight \(G_I\). The general-weight angle statement
follows immediately from the unit-weight one. Each \(G_I\) changes
only by addition of a nonnegative multiple of the corresponding
top input. In particular a tied negative can change its sign
bound only in these two rows, and only if the top gate is on.
None of the nine exception rows has a tied top input.

### Exact proof of the angle tests

For \(r<400\) and the five larger isolated rows, the verifier
sums the strict gradients by coin rows. In each row the strict
positions are
\[
 0\le p\le\min\{L,\lfloor(b-tc-1)/r\rfloor\},\qquad p\ne c.
\]
Summing the positive and negative ranges separately gives the
three coordinates of the gradient. Enumerating the subsets of
the tie list gives the stated inner products. For a row continuing
in \(L\), the strict set and tie set do not change, by the cap
argument. The code verifies that none of these continuing rows
has a top tie even at its first length.

For the infinite tails split the families into four progressions
\(r=r_0+d i,\ i\ge0\), with
\[
 (d,r_0)=(1,400),(2,401),(3,400),(3,401).
\]
Each strict gradient has polynomial coordinates of degree at most
three on each progression. To see this use the full lines of
Section 3, whose signed feature sum is
\[
 (n,\ n(n+1)/2-S(n),\ S(n)),\qquad n=6r/d-1.
\]
Here the full lines are strictly active since \(b>tn\).
For \(s=n+j\), the upper strict coin index is
\[
 \left\lfloor\frac{(6-j)r+\min(d,2)-1}{d}\right\rfloor .
\]
There are exactly five nonempty remaining lines for these large
members. Their lower index \(\max(1,s-L)\) is constant along each
progression using the first valid length. The upper indices and
the diagonal split \(\lfloor s/2\rfloor\) are affine in \(i\).
The upper index lies above \(s/2\) for \(j=1,2\) and strictly
below \(s/2\) for \(j=3,4,5\). In the latter case it can equal
\(\lfloor s/2\rfloor\) when \(s\) is odd. Summing the features in the two ranges
adds polynomials of degree at most two. This proves the degree
bound. The tie lists in Section 5 are affine with fixed labels on
each progression, and no tied input reaches the top row.

Consequently all signed tie projections
\(y_{pc} x_{pc}\cdot G_I\) and all products \(G_I\cdot G_{I'}\)
are polynomials of degree at most six, indexed by the same ordered
tie subsets throughout each progression. For each polynomial \(P\)
the verifier uses its first seven values to check
\(P(0)>0,\ \Delta^j P(0)\ge0\) for \(1\le j\le6\).
The identity
\(P(i)=\sum_{j=0}^6 \binom ij\Delta^jP(0)\)
proves strict positivity for all \(i\ge0\).
This completes the angle proof. It uses positivity of the inner
products, without asserting linear independence of every pair
of gradients.

## 7. A consequence for eventual signs

Suppose the training logits tend to zero, a neuron has an
eventually fixed strict readout sign \(\sigma\), and its hidden
vector converges to a nonzero point on a ray in Theorem 1. These assumptions make
sense at arbitrary finite width. If its mask changes infinitely
often, then \(\sigma=-1\) and its endpoint must be one of
\[
 \begin{array}{c|c|c}
 u_* \text{ up to positive scale} & L & \text{only possible recurrent tie}\\\hline
 (12,-1,-2) & 8 & (2,5)\\
 (10,-1,-3) & 5 & (1,3)\\
 (135,-7,-10) & \ge17 & (5,10).
 \end{array}                                            \tag{9}
\]
This is a necessary condition, with no assertion that the three
possibilities are attained.

Indeed a tied input whose projected gradient has a common strict
sign over all remaining masks is eventually strictly monotone
in preactivation. The actual gradients converge to their masked
values uniformly over the finite list of masks, in the sense that
the difference from the corresponding current masked value tends
to zero. The direction of motion is the sign of the projection
times \(\sigma\). Its convergence to zero forces the gate to stay
on when decreasing, off when increasing. This argument does not
require a lower bound on the magnitude of the readout.

For a positive readout, all tied negatives therefore stabilize
except possibly when there is a top tie. In that case the top gate
has strictly positive projection in every mask, hence must be off
on a tail. This restores strict negative projections for the
negative ties. Only matching-label gates could then change.
The [finite potential argument](ALL-DIVERSITY-ORIGIN-MASKS.md)
excludes infinite change in this case.

For a negative readout, if there is a top tie it is the only
positive tie on that row of the classification. It stabilizes by
its strict positive projection. Only matching-label gates could
then change, again impossible by the finite potential. For all
other rays, every negative tie is eventually off. Apart from
the single listed positive exception, if any, all positive ties
are eventually on. For recurrence the remaining positive tie needs
nonpositive projection when off and nonnegative projection when
on. Otherwise one of the two transitions is eventually impossible.
The last column of the table leaves exactly (9).

This consequence concerns the eventual-sign branch. The angle
estimates do not alone rule out convergence with infinitely many
readout reversals, nor do they classify rays balanced at just one
diversity. The general fixed-step selection question remains
separate.

## Reproduction

Run `python -B verify_o8_persistent_classification.py` in this directory
using Python 3.10 or later, with assertions enabled. It requires
only the standard library. The verifier checks the shell, tie and
gradient formulas independently against 18,000 direct small grids,
then the 879 bounded-parameter rows, 28,126 polynomial progressions,
the 19 additional rows, the finite angle table and four infinite
angle progressions. The exhaustive bounds and degree arguments
above are needed to interpret the finite computations.
