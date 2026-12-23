# A fixed one-parameter correction in the full degree-32 coefficient box

Let $k=8$, $n=4k=32$ and use six real nonscalar products from
$1,X$ with free linear combinations. Write
$$
 Q=X^4+A X^2+B X+C,\qquad e\in\Pi_4.
$$
Subscripts on the input polynomials denote ordinary coefficients.
There is **no bound** on $A,B,C$ or any coefficient of $e$.
In particular $e$ has an independent cubic coefficient.
Each center itself is exact. Use $X^2,X^3,X^4$, then square
$Q$ three times and restore $e$ at readout.
The quartic $Q$ is monic and centered. Targets can vary in **all
33** coefficients, including the leading two.

We give a one-variable test that implies the uniform estimate for
ordinary balls. Its exceptional parameters are uniform even after
allowing 21 other coefficients to vary simultaneously. The argument
uses only the degree-32 results.

## 1. Statement

Write
$$
 J=\{3,7,11,15,19,23,27\},\quad
 K=J\cup\{28,29,30,31,32\},\quad E=\langle1,X,X^2,X^4\rangle .
$$
There is a fixed rational polynomial $D$ supported on $J$ with
$D_{27}=1$ for which the following holds. Put
$$
 V=X^{31}+X^{32},\qquad P=P_0+tV+t^2D,\qquad -1\le t\le1.
$$
Fix any $M>0$ and arbitrary values $(P_0)_i\in[-M,M]$ for $i\in K$.
Define the exceptional set of $t$ by the condition that **some**
choice of the remaining 21 coefficients of $P_0$ in $[-M,M]$
fails the regular program tests below at
$$
                      Q^8+e+rP.                                    \tag{1}
$$
For $r>0$ sufficiently small, this exceptional set has length
$O_M(r^\alpha)$ for some $\alpha>0$, uniformly in the entire data
$Q,e,((P_0)_i)_{i\in K}$. The number of intervals and points is
uniformly bounded. The statements concern the given center, with
uniform constants over all centers.

Here a pass gives exact output, an analytic local section in all
coefficients and actual products of degree at most 32. To make the
pass set semialgebraic one may use the monic polynomial maps of
[SIX-HOLDER §§1–2](SIX-HOLDER.md), requiring an invertible square
differential at a preimage after leading normalization. All regular
sections used here pass that test. Indeed their raw programs vary
smoothly in a neighborhood. Their ordered histories there reduce
to the listed maps by smooth basis normalization, so differentiating
the resulting right inverse gives a nonsingular differential. To see
that a particular center has a listed ordered history even when it
is special, approximate it by generic outputs on the section and
use relative closedness of the finitely many histories, then relative
openness. The normalized maps also provide analytic local sections
by inversion and the polynomial realization in the same reference.

**Consequences.**

1. The fraction without such programs in any ordinary radius-$r$
   ball or cube at $Q^8+e$ in $\mathbb R^{33}$ is $O(r^\alpha)$.
   In fact the same estimate holds in the 12 specified coordinates
   after taking the **union** of failures over the other 21
   coordinates of the box.
2. There are constants $m,L>0$ with $m$ an integer such that one
   of the $m+1$ values $t_j=jL r^\alpha$, $0\le j\le m$, works
   simultaneously for all 21 free entries. Thus any point in the
   ordinary coefficient cube can be corrected by changing the top
   two coefficients by the same amount $O(r^{1+\alpha})$ and
   adding a multiple of $D$ of size $O(r^{1+2\alpha})$. All other
   coefficients are unchanged. No claim of best exponent is made.

For the first consequence use $M$ large enough to contain
$[-1,1]^{12}-tV-t^2D$ on $K$ for every $|t|\le1$. For each $t$
translate the 12-dimensional unit box by $-tV-t^2D$. Integrating in
$t$ and then in the translated coordinates bounds the projected
exceptional volume by the length estimate times a constant. The
box estimates imply the ball estimate by a fixed volume ratio.
For the second take $m$ at least the uniform number of exceptional
components and $L$ larger than the constant in the length estimate.
When $r$ is small the displayed parameters are in $[-1,1]$. Each
exceptional component meets at most one of them.

## 2. Joint limits and centering

Let $H$ be the nonzero homogeneous polynomial of
[PURE-UNIFORM-32](PURE-UNIFORM-32.md). Rational points in the
complement of $H=0$ with nonzero last coordinate exist by openness.
Normalize one of them to last coordinate one and use its entries
for $D$. This proves existence of the direction without specifying
one particular vector.

Take any sequence $r\downarrow0$ with moving centers and fixed-slot
offsets. Pass to a subsequence where the 12 offsets converge.
All further subsequences used to choose scales and shapes below
can be taken before fixing $t$ or the other 21 entries. We prove
that for almost every fixed $t$, all choices of these 21 entries
pass eventually. All coefficient estimates are uniform over those
choices on the given subsequence.

If $Q$ is bounded along a subsequence, take $R=1$. Otherwise take
a subsequence with $R=\max(|A|^{1/2},|B|^{1/3},|C|^{1/4})\to\infty$.
We may take $R\ge1$ throughout. Write
$$
 q=R^{-4}Q(RX)=X^4+aX^2+bX+c,\quad
 \lambda=1+rP_{32},\quad h=-\frac{rP_{31}}{n\lambda},\quad
 \tau=h/R .
$$
Take $q\to q_*$ with limiting coefficients $a_*,b_*,c_*$.
Substituting $RX+h$ and dividing by $\lambda R^n$ gives, modulo $E$,
$$
 \begin{aligned}
 Y &= q^k+W+L X^3,\\
 W &=\lambda^{-1}\left(q(X+\tau)^k+
       r\sum_{i=0}^n P_i R^{i-n}(X+\tau)^i\right)-q(X)^k,\\
 L &= \frac{e_3+4h e_4}{\lambda R^{29}}.
 \end{aligned}                                                       \tag{2}
$$
Here $\deg W\le30$ and $W=O(r)$. These changes are free and
reversible. All physical tests below allow arbitrary restoration
of $E$ in the centered coordinates. In particular no size is lost
through the discarded $e_0,e_1,e_2$ or the even part of the last
two readouts.

For a positive choice $s=1$ or $r$, set
$$
   u=e_3/(s R^{29}),\qquad v=r e_4/(s R^{29}),\qquad
   L/s=u/\lambda-vP_{31}/(8\lambda^2).                              \tag{3}
$$
For bounded $(u,v)$ take a convergent subsequence. The limit is an
affine function of $t$ and is identically zero only if both limiting
coefficients vanish. For unbounded $(u,v)$ take a subsequence with
norm tending to infinity and with convergent unit vector. Then
$|L/s|\to\infty$ outside at most one value of $t$. This handles
possible cancellation of the two unbounded coefficients.

## 3. A common use of the cubic-layer test

Write
$$
          \gamma=Y_{29},\qquad \Delta=Y_{27}-\tfrac78Y_{30}Y_{29}.
$$
Choose $\widehat q$ by matching degrees 30, 29 and 28 in
$\widehat q^k$ to $Y$. This gives $\widehat q-q=O(r)$ independently
of $L$. In the expansion of $Y-\widehat q^k$ in
$X^l\widehat q^i$, $0\le l<4$, use the cubic part
$$
           X^3\left(\Delta\widehat q^6+
                        \sum_{j=1}^6 C_j\widehat q^{6-j}\right).
$$
The other nonfree coefficients are $O(r)$ and have $i\le6$.
We have $C_6=L+O(r)$ and $C_1,\ldots,C_5=O(r)$. To first order,
one obtains the cubic coefficients excluding $L$ by expanding $W$
in the original basis of $q$, with error $O(r^2)$. Indeed changing
the basis on $W$ costs $O(r^2)$, and the first variation
$k q^{k-1}(\widehat q-q)$ has no cubic layer. The single term
$LX^3$ never changes basis.

Assume $\Delta\ne0$ and put
$$
 N=\max_{1\le j\le6}\left|\frac{3C_j}{\Delta}\right|^{1/j}.
$$
The sufficient conditions used below are simply
$$
                     N\to\infty,\qquad |\Delta|N\gtrsim r .          \tag{4}
$$
In fact $|3C_j/(\Delta N^j)|=O(N^{1-j})$ for $2\le j\le5$.
Only positions 1 and 6 can remain significant. In the notation of
[CUBIC-PAIRS-67 (2)](CUBIC-PAIRS-67.md), put
$f=(\Delta/3)^{1/3}N^{-2/3}$ with the signed real cube root.
Then $|f|^4N=O(|\Delta|^{4/3}N^{-5/3})$ and the other table entries
tend to zero. The largest pure, first and second layer bounds are
respectively
$$
 O(rN^{-2}),\qquad
 O\big(r(|\Delta|N)^{-1/3}N^{-1}\big),\qquad
 O\big(r(|\Delta|N)^{-2/3}\big).
$$
All tend to zero by (4). Thus (4) implies eventual success.

## 4. Bounded quartics

Here $R=1$. Use (3) with $s=r$. If $L/r$ stays bounded and
$q_*\ne X^4$, apply the open neighborhood of $q_*^8$ from
[PURE-CENTER-32](PURE-CENTER-32.md), restoring the readouts.
If $q_*=X^4$, the $J$ coordinates of $(W+LX^3)/r$ have a limit
of the form
$$
                     z_0+t z_1+t^2 D|_J .
$$
Indeed the linear terms removed in leading normalization and
centering at $X^{32}$ are supported only in degrees 32 and 31.
The contribution of $L/r$ is affine. Evaluating $H$ has top
coefficient $H(D|_J)\ne0$. Outside finitely many parameters the
uniform theorem in PURE-UNIFORM-32 applies, enlarging the radius
by a fixed factor to put all direction coordinates in the unit box.

If $|L|/r\to\infty$, use the first variation of $\Delta$.
It is linear in $P$ at $r=0$ and independent of the unbounded
readout. Only degrees at least 27 contribute, and the coefficient
of $P_{27}$ is one. Consequently $\Delta/r$ has a monic quadratic
limit in $t$. Outside at most two roots, $|\Delta|\asymp r$ and
$N\gtrsim(|L|/r)^{1/6}\to\infty$. Apply (4).

## 5. Unbounded quartics

Here $R\to\infty$ and $\max(|a_*|,|b_*|,|c_*|)=1$.
Use (3) with $s=1$. If $L\to0$ use the open pure-power neighborhood.
If $|L|\to\infty$ use
[ORDINARY-356 (1)](ORDINARY-356.md), since the cubic coefficient
is unbounded and all coefficients in degrees 7 through 30 are
bounded. This leaves the case $L\to L_*\ne0$ finite, after
excluding at most one parameter in (3).

### 5.1. A nonzero limiting linear coefficient of the quartic

Suppose $b_*\ne0$. From (2),
$$
        W/r=P_{32}(X^n-q^k)+O(1/R+r).
$$
In the cubic layer of $X^n-q^k$, expansion of
$(q-aX^2-bX-c)^k$ and reduction by $X^4=q-aX^2-bX-c$ gives
$$
 [X^3q^6]=56ab,\qquad [X^3 q^5]=56b(9a^3-6ac-b^2).                \tag{5}
$$
For almost every $t$, the limiting $P_{32}$ is nonzero. If
$a_*\ne0$, (5) gives $|\Delta|\asymp r$. If $a_*=0$, it gives
$|C_1|\asymp r$.

We must ensure that the second case permits division by $\Delta$
even when it is much smaller than $r$. Along the correction curve,
$\lambda^5\Delta$ is a polynomial in $t$ of degree six with
leading coefficient $r^5/R^5$. Indeed the only quadratic entry
of $P$ among degrees 27 and above is $P_{27}$ with coefficient
one. Its contribution is $rP_{27}\lambda^4/R^5$. All remaining
terms have degree at most five after clearing the denominator.
This expression is independent of the 21 free coefficients.
Removing a countable union of finite root sets ensures
$\Delta\ne0$ for every retained term of the sequence.
In either case $N\gtrsim|\Delta|^{-1/6}\to\infty$ from $C_6$.
When $a_*=0$ also $N\gtrsim r/|\Delta|$ from $C_1$. This proves
(4) without a lower bound on $|\Delta|/r$.

### 5.2. Vanishing limiting linear coefficient

Suppose $b_*=0$. Modulo $E$ the limiting center is
$q_*^k+L_*X^3$, with highest odd degree three. Write
$\delta=|b|+r/R$. Every odd coefficient of degree at least five
is $O(\delta)$ in (2). The undisplaced odd part of $q^k$ is
$O(|b|)$, the translation is $O(r/R)$ and the perturbation in
degrees below 32 already carries $r/R$.

The first two odd entries obey
$$
 \begin{aligned}
 \gamma &= k b-\frac{r P_{31}}{nR}(n-2)k a+o(\delta),\\
 \Delta &= -\frac{r P_{31}}{nR}\,2k(k-1)(2c-k a^2)+o(\delta).
 \end{aligned}                                                       \tag{6}
$$
For the translation coefficient in the second line use
$(n-4)(kc+\binom{k}{2}a^2)-\frac{k-1}{k}(ka)(n-2)ka$.
The error terms before division by the bounded leading factors
belong to the ideal $(rb,r/R^2,r^2/R)$ in the polynomial ring
with $1/R$ as variable. Thus (6) remains valid even for extremely
large $R$.

Pass to a further subsequence with $b/\delta\to\beta$ and
$(r/R)/\delta\to\nu$. Then $|\beta|+\nu=1$. If $\nu=0$,
$\gamma/\delta$ has nonzero limit. Otherwise the limits of
$\gamma/\delta,\Delta/\delta$ are affine functions of $t$,
with at least one nonzero slope because $(a_*,c_*)\ne(0,0)$.
Outside at most one more parameter,
$\max(|\gamma|,|\Delta|)\gtrsim\delta$.

In [ODD-EVEN-32 (1)](ODD-EVEN-32.md) take $d=13$ at the limit.
The intervening coordinates $r_j$, $2\le j<13$, depend linearly
on the higher odd coefficients with coefficients bounded as
$Y_{30}$ stays bounded. They do not see $LX^3$, and are all
$O(\delta)$. A failure would give
$$
 \delta^{1/12}\lesssim
       \max(|\gamma|^{1/13},|\Delta|^{1/12})
       \lesssim \max_{2\le j<13}|r_j|^{1/(13-j)}
       \lesssim \delta^{1/11},
$$
which is impossible for $\delta\to0$. This finishes the
subsequence argument.

## 6. Uniformity and power bounds

For every sequence of moving data there is now a subsequence
along which the indicators of the exceptional sets tend to zero
for almost every $t$. At fixed admissible $t$ the estimates are
uniform over the remaining 21 coefficients. Equivalently, if
failures persisted at infinitely many indices, choosing any
failing 21-tuple at those indices would contradict the same
argument. Bounded convergence therefore implies that the supremum
of exceptional lengths tends to zero.

The exceptional-set relation is semialgebraic, including the
existential quantifier over the other 21 coordinates. After
quantifier elimination a fixed finite set of polynomials in the
single variable $t$ bounds the number of intervals and points in
every fiber. The fiber lengths are semialgebraic functions by
quantifying over their ordered endpoints. The bounded supremum
over all offsets and centers is again semialgebraic. A nonnegative
semialgebraic function of one positive variable tending to zero
is $O(r^\alpha)$ for some $\alpha>0$. Indeed its graph is
contained in the zero set of a nontrivial polynomial $F(r,x)$.
Remove all factors $r$. If $F(0,x)$ vanishes to order $l$ at zero,
then $x^l\lesssim |F(0,x)|\lesssim r$ along the graph.
This proves both the length and component assertions of §1.

### A separate proof of the volume step by coordinate erosion

The following general observation does not require computing
high-dimensional volumes as semialgebraic functions. Suppose
$A\subset[-1,1]^m$ varies in a fixed semialgebraic family and
$\iota(A)$ is the supremum of the radii of closed axis-parallel
cubes contained in it, using zero for an empty set. Uniformly,
$$
                           |A|\lesssim \iota(A).
$$
In fact for $u>\iota(A)$ define $A_0=A$ and
$A_i=\{x:x+[-u,u]e_i\subset A_{i-1}\}$ using the coordinate
vectors $e_i$. All intermediate families are semialgebraic,
so their one-dimensional fibers have uniformly bounded numbers
of intervals and points. On each line in the direction $e_i$
at most $2u$ of length is lost per interval. Fubini gives
$|A_{i-1}|-|A_i|\lesssim u$. The last set $A_m$ is empty, since
the sum of these $m$ segments is the whole cube. Let $u$ decrease
to $\iota(A)$.

Applied to the projected exceptional sets in the original
12-dimensional direction cube, the preceding subsequence argument
rules out any fixed positive inradius as $r\to0$. Otherwise take
a limiting cube center and use the correction curve through the
moving cube centers. It would be wholly exceptional on a fixed
parameter interval about zero. The supremum of the inradii is
semialgebraic by real quantification, so the same power argument
and the erosion bound give uniform volume decay independently.

### Symbolic replay

Run `python -B full_box32_audit.py` with Python and python-flint,
assertions enabled. The [calculation](full_box32_audit.py)
checks the numerator of $\Delta$, (5), both leading terms and
the error ideals in (6), the higher odd coefficients and the
readout transformation. See the
[replay](full-box32-audit-replay.txt). The section certificates
are those of the linked degree-32 results.
