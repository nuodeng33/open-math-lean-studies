# O8 — weak itineraries at a discontinuity and a curvature restriction

## 1. A scalar bound without an arithmetic test

Let $\beta>1$ and $a>b$ be real numbers. Consider
\[
 x\mapsto\begin{cases}\beta x+a&x\le0,\\
                       \beta x+b&x\ge0 .
          \end{cases}                                         \tag{1}
\]
At **every** visit to zero either choice is permitted independently.
For a bounded initial interval let $N_n$ count the possible length-$n$
branch words with these weak inequalities. Then
\[
                 N_n=O((n+1)\beta^n).                         \tag{2}
\]

For background see Barnsley, Steiner and Vince,
[Critical itineraries of maps with constant slope, Theorem 1](https://www.irif.fr/~steiner/critical.pdf#page=5),
relating the slope to growth of a symbolic space.
We give a short gap argument for the exact tie convention needed
here and claim no priority for scalar entropy estimates.

Strict words have count $O(\beta^n)$ by the cutting argument of
[the scalar word lemma, §1](SCALAR-SWITCH-ENTROPY.md). Indeed for
fixed $k$ with $\beta^k>2$, the finitely many distinct cut points
for the next $k$ steps have some positive minimum spacing (or take
any spacing for at most one point). A strict interval with image
length $t$ has at most $2+Ct$ possible next blocks. Sum over
intervals using total image length at most the original length
times $\beta^n$, and iterate the recursion in jumps of $k$.

### Two returns from zero

The first decision at zero determines a trajectory up to the first
return to zero, if any. Suppose **both** choices return, in $l,r$
steps respectively. We claim
\[
                        \beta^{-l}+\beta^{-r}\le1.             \tag{3}
\]
We must have $a>0>b$ since otherwise at least one choice starts
a trajectory moving strictly away from zero forever. Each excursion
has no repeated point before return since a repeated nonzero point
would give a deterministic cycle avoiding zero.

Use the ordered union of the two finite excursions, including zero.
Its least point is $b$ and its greatest point is $a$. Indeed any
negative point followed by a nonincreasing step stays negative
forever by monotonicity of that branch. Thus the minimum has a
nonnegative predecessor. It is at least $b$, with equality only
immediately after the right choice. The maximum follows by reversal.
In particular the minimum belongs only to the right excursion and
the maximum only to the left one.

Call the open intervals between consecutive points gaps. Each gap
maps increasingly across one or more complete gaps, since the
one-sided endpoint images belong to the ordered set. Follow the
gap immediately **left** of each successive point of the left
excursion, starting at zero. It exists throughout by the minimum
observation. Its image covers the gap immediately left of the next
point as the rightmost gap in that image. We have a simple directed
cycle of length $l$. Similarly the right excursion follows
right-adjacent gaps, taking the leftmost covered gap at each step,
in a simple cycle of length $r$.

The cycles share a gap. The least point belonging to the left
excursion has a predecessor in the ordered list and that predecessor
belongs to the right excursion. From a shared gap both cycles may
initially follow the same edges. They must eventually differ.
Otherwise simplicity makes the cycles identical and every visited
gap maps across just one gap since both extreme choices agree.
Image lengths would increase by a factor $\beta$ at every edge
of a cycle, impossible. Base the two cycles at the first divergent
gap $I$. Pulling $I$ back along the two loops gives disjoint open
subintervals of $I$ of lengths $|I|\beta^{-l}$ and $|I|\beta^{-r}$,
since their first images belong to different gaps. This proves (3).

The count $Z_n$ from zero satisfies $Z_n=Z_{n-l}+Z_{n-r}$ once
$n\ge\max(l,r)$, giving $Z_n=O(\beta^n)$ by induction and (3).
If at most one choice returns, $2(n+1)$ suffices. At a first hit
of zero at $j$ we have $O(\beta^j)$ strict prefixes and
$O(\beta^{n-j})$ continuations. Adding the strict words proves (2).

### Consequence for the mixed two-gate theorem

In [that theorem](MIXED-DOUBLE-POSITIVE-PROJECTIONS.md) retain
the structural assumptions through (1) of that note **except**
$a\gamma\ne b\alpha$. Neither that independence condition nor
an algebraic unit test is needed. Sections 1–2 and the first
paragraph of §3 there use none of them. They leave the two words
$(00,11),(01,11)$ on the compact range
\[
     1/(256L^2)\le q\le D_{00}/D_{11}+o_{\eta\to0}(1)<1.
\]
Use this range directly, allowing even a constant pair word.
The normalized variable $V/(\eta A)$ is bounded by summation
of the shrinking tail as in that §3. The scalar slope
is $\beta=q^{-2}>1$ and the two constants are
$\beta(E_{00}-q E_{11})>\beta(E_{01}-q E_{11})$.
By (2) the weak growth rate is at most $q^{-2}<q^{-4}$ throughout
this compact range. The finite-block transfer of the scalar word
lemma therefore works regardless of the ratio of gradient norms.
The determinant and transverse volume bounds for each word need
only the two independent tied **inputs** fixing the limiting line.

## 2. Bounded switching with an eventual readout sign

Consider a one-live bounded trajectory converging to $(0,u_*)$
with a strictly active training point, a fixed eventual readout
sign $s$ and a training mask changing infinitely often. Suppose
exactly one input $X$ changes status on a tail, of label $-s$.
Other inputs may be tied at the limit if their status is fixed
on the tail. Write $A=s a>0$ and use oriented half-gradients
$k_j=s\sum_{i\ {\rm on}}\omega_i y_i x_i/2$, where $j=0,1$
denotes whether $X$ is off or on. Assume that
\[
 k_1=k_0-\omega_X X/2,\qquad
 X\cdot k_0\ge0\ge X\cdot k_1,\qquad
 w=\operatorname{proj}_{X^\perp}k_0\ne0 .
\]
Put $Q=\frac{\eta}{4}\sum_i\omega_i[u_*\cdot x_i]_+^2$.

**Theorem.** For every fixed $\delta\in(0,1/2)$ and fixed data,
the basin of these trajectories with $Q\ge\delta$ is null under
any absolutely continuous initialization for every sufficiently
small fixed positive step. The step bound can depend on $\delta$.
This assertion applies in particular to the bounded switching
term in [the length-five and length-six theorem](L56-SELECTION-REDUCTION.md).
It does not give a single step threshold for all positive $\delta$.

### A one-sided decay estimate

The readout increment tends to zero, so $k_j\cdot u_*=0$ for both
masks, since $X\cdot u_*=0$. The two orthogonality conditions put
the possible limits on a fixed line. On the tail, with
$z=X\cdot u$ and $j=\mathbf1_{\{z>0\}}$, the exact first order
form of the simultaneous update is
\[
 A'=(1-Q_i)A+\eta k_j\cdot u,\qquad
 u'=u+\eta A(k_j+o(1)),\qquad Q_i\longrightarrow Q .
\]
Use the integrated sigmoid derivative as in
[the two-mask calculation](L6-NINE-TENTHS.md#1-the-ray-and-the-ratios).
The projection $w\cdot u$ tends to zero and increases by
at least $\eta A\|w\|^2/2$ eventually. Therefore on a late tail
\[
 k_j\cdot u=w\cdot u+\frac{X\cdot k_j}{\|X\|^2}z
       \le w\cdot u\le-\eta A\|w\|^2/2 .
\]
In particular $Q<1$. Put $\lambda=1-Q$. For fixed step the ratio
$R=A'/A$ is eventually bounded by $\lambda$ from above.
Summing the displacement bound $\|\Delta u\|\le\eta B A$ with
$B=2L+1$ gives
\[
 \|u-u_*\|\le \eta B A/\delta,\qquad
             |R-\lambda|\le |Q_i-Q|+\eta^2 B^2/\delta.        \tag{4}
\]

### Small ratios

When $\lambda\le1/2$, slice by the initial readout of a late tail,
as in [the fast-limit argument](ALTERNATION-AND-NULL-FAST-LIMITS.md#3-why-the-fast-tail-has-zero-volume).
The derivative at the limiting state in $(A,u)$ coordinates on
each of the two analytic mask extensions is
\[
                  \begin{pmatrix}
                   \lambda&\eta k_j^\top\\ \eta k_j&I
                  \end{pmatrix}.
\]
On a small bounded ball use upper left bound $0.6$, off-diagonal
norms at most $0.05$ and lower right distance from identity at most
$0.05$. These hold for sufficiently small step by continuity.
Differences on a common word starting with
$|\Delta A|\le\|\Delta u\|$ preserve this cone and satisfy
$\|\Delta u'\|\ge0.9\|\Delta u\|$ by integration on the ball.
After $n$ steps on a fixed slice and word, the hidden volume
is $O(2^{-2n})$ by the distance in (4) to the fixed line.
The inverse on the hidden image is Lipschitz with constant
$0.9^{-n}$. Summing over words bounds the initial slice volume
by $O((2\cdot 2^{-2}/0.9^3)^n)$, which tends to zero.
Use Fubini, countably many balls, tail starts, and finite-time
absolute continuity as in the cited argument.

### Larger ratios

For $1/2\le\lambda\le1-\delta$ use $x=z/(\eta A)$.
By (4) it remains in a common bounded interval. Its sign is the
gate bit and
\[
             x'=\frac{x+X\cdot k_j+o(1)}{R}.
\]
After taking sufficiently late tails the errors relative to (1)
with $\beta=1/\lambda$ and offsets $(X\cdot k_j)/\lambda$
tend uniformly to zero as the step bound shrinks. The offsets are
strictly ordered even if one is zero. For each fixed $\lambda_0$
in the compact interval, (2) gives a block length $n$ with
$N_n\lambda_0^{2n}<1$. Choose rational $0<b<\lambda_0<d<1$
with $N_n d^{3n}<b^n$. In a neighborhood of $\lambda_0$ and at
small enough steps every late block belongs to this same weak word
list. Otherwise a fixed forbidden word and convergent subsequence
of bounded initial coordinates with parameters tending to
$\lambda_0$ and errors tending to zero would realize that word
with weak inequalities. A finite subcover gives a common step
bound. Shrink neighborhoods and step bounds as needed so that
$R<d$ on the tail and both endpoint determinants
$\lambda-\eta^2\|k_j\|^2$ exceed $b$.

Localize to a bounded ball where each extension is injective with
absolute determinant at least $b$. The terminal volume after $hn$
steps is $O(d^{3hn})$ by (4) and the readout bound. For each of
at most $N_n^h$ words the inverse volume costs at most $b^{-hn}$,
so the total tends to zero. Countable localization and finite-time
absolute continuity finish the proof.

### Application

For the bounded positive-readout event at lengths five and six
the [finite reduction](L56-SELECTION-REDUCTION.md#4-when-the-bounded-contribution-vanishes)
leaves a single negative tie with the stated slopes and independent
gradients, or the length-six $9/10$ ray. In the latter case $U$
in [the corresponding table](L6-NINE-TENTHS.md) increases strictly
to zero, so stays negative. The only changing gate has projections
$141,-45$ in the stated units. Its two gradients are independent.
All other multiple rays have already been excluded for that event.
Taking a finite minimum of step bounds therefore gives the same
selection law with $\Pr(\mathcal B)$ replaced by
$\Pr(\mathcal B,\ Q<\delta)$. For each fixed $\delta$ the theorem
also holds after a finite one-survivor reset. The low-curvature
event and its probability remain unresolved.

## 3. Checks

Run `python -B verify_o8_weak_returns.py` with SymPy and assertions.
Three algebraic calculations test first returns and their cycles.
They include equality in (3) for lengths two and three and two
length-five cycles sharing an edge before divergence. This last
example explains the need to move to a divergent gap. The geometric
tests of §1 cover respectively 6, 16, 39, 63, 127 and 179 isolated
mixed double rays with nonnegative limiting probe at lengths five
through ten. These are counts of applicable directions, with no
claim of an exhaustive convergence proof above length six.
The scalar argument and its two dynamical applications were
checked in a separate AI context. The script does not establish
the infinite-time or measure claims.
