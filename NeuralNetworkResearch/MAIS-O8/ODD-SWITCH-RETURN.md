# O8 — central odd denominators and the bounded switching term

## 1. Statement and notation

Use [the single-gate setting and normalization](RATIONAL-SWITCH-RETURN.md).
Write $h=\eta\|w\|$ for the transverse gradient scale and
$k=\eta\omega_X\|X\|/2$ for the jump scale. These are positive
fixed multiples of the step. We prove the following complement
to the rational and symmetric cases.

**Theorem.** If $k/h\le1/2$ and the slope fraction in lowest
terms satisfies $|2p-r|=1$, with $0<p<r$, the bounded switching
basin is null at sufficiently small fixed steps.

Reverse the normal orientation if necessary so that $r=2m+1$
and $p=m+1$, $m\ge1$. In the coordinates of §§1–2 of the cited
proof use $x=Z/(kA)$, $y=D/A$ and $c=\alpha-\mathbf1_{\{x>0\}}$,
where $\alpha=p/r$. Use $d_0,d,y_0,y_*$ from that proof.
In its low-curvature range $Q\le d$, $h\le d_0=d+O(d^2)$ and
$K=k/d\le1/2+O(d)$. On any sufficiently late tail we have
\[
 y=y_*+O(d^2),\quad R=A'/A=1-d+O(d^2),\qquad
 x'=\frac{x+c}{1-d+k^2cx}+O(d^3).
                                                               \tag{1}
\]
Estimates have constants depending on fixed data and $r$. Time
errors in the original normalized two-coordinate map can be made
smaller than any fixed positive power of $d$ on a tail. For fixed
$Q$ separated from zero use the [earlier curvature result](WEAK-RETURNS-AND-CURVATURE.md)
as before.

## 2. The two words at zero

Use the length-$r$ rotation word $W_+$ for the open interval
$(0,1/r)$ and $W_-$ for $(-1/r,0)$. At time zero the corresponding
signs are positive and negative. At time $1$ the two orbits from
zero have values differing by one and by time $2$ they coincide.
At all interior times $1,\ldots,r-1$ the two one-sided orbits from
zero are strictly away from zero. Thus near zero either first sign
specifies the next $r$ steps. Denote the two block updates on $x$
by $T_+,T_-$, using the smooth continuations for each prescribed
word and including the errors of (1). The first-order formulas are
\[
           T_+(z)=z+rdz+O(d^2),\quad
           T_-(z)=z+d(1+rz)+O(d^2).
\]
The positive block needs one further term. Uniformly on a fixed
neighborhood of $[0,1/r]$ for its prescribed word,
\[
 T_+(z)=z+rdz-r\theta d^2+O(d^2|z|+d^3),\qquad
 \theta=\frac{r^2-1}{24r}\left(1-\frac{2K^2}{r^2}\right).
                                                               \tag{2}
\]
Indeed one step in (1) has second-order term
$d^2(x+c)(1-K^2cx)$. The unperturbed orbit from $0^+$ has
$v_0=v_r=0$, $v_{2i}=i/r$ and $v_{2i-1}=-(m+1-i)/r$ for
$1\le i\le m$. With $c_j=v_j-v_{j-1}$, the accumulated second
coefficient at zero is
\[
 \sum_{j=1}^r(r-j+1)v_j-K^2\sum_{j=1}^r c_jv_{j-1}v_j
 =-\frac{r^2-1}{24}+K^2\frac{r^2-1}{12r^2}.
\]
Substitution of the two progressions gives the equality using
$\sum i=m(m+1)/2$ and $\sum i^2=m(m+1)(2m+1)/6$.
The second coefficient has bounded derivative on the fixed
interval. Composing a fixed number of steps preserves the
third-order remainder. In particular $\theta$ is uniformly positive.
For $r\le23$ it is bounded strictly below one, whereas for
$r\ge25$ it is bounded strictly above one, since even
$(25^2-1)(1-2(0.51)^2/25^2)/(24\cdot25)>1$.

## 3. Which words can occur

The following discussion ignores eventual periodic words. For each
such word nullity follows by the three-dimensional shrinking-volume
argument of [the symmetric proof, §3](SYMMETRIC-SWITCH-RETURN.md#3-pairing-on-the-actual-trajectory).
A single step has ratio at most $1-d+O(d^2)$ and absolute
endpoint determinant at least $1-d-O(d^2)$.

Choose a late block start with $|x|\le1/(2r)+O(d)$. There is one
among any $r$ consecutive times by the rotation grid modulo one
and the representative interval in (2) of the rational proof,
which contains zero in its interior. A negative start in this
range follows $W_-$ until the next block, advancing by at least
$d/3$ as long as the starts stay negative. Thus we can start
with a positive value no larger than $1/(2r)+O(d)$.

From any such positive start follow full $W_+$ blocks. The only
ways to depart are the following, as the sign margins of the
unperturbed word are uniform except at the two boundary times.
Let $j_*$ be the index in $1,\ldots,r-1$ with $j_*p\equiv-1\bmod r$.

* **Forward.** At index $j_*$ the sign becomes positive near the
  upper endpoint $1/r$. Use this very time as the next start.
  Its value lies in $(0,d+O(d^2)]$ by comparison with the previous
  $j_*$ value. The two values differ by $d+O(d^2)$ by (2) and
  the prefix expansion $H(z)=z-1/r+O(d)$ with smooth part
  of derivative $1+O(d)$. The previous prefix exists because
  the initial block was away from $1/r$.
* **Backward.** A complete positive block ends at a negative
  value. That value is at least $-C d^2$ by (2). Take the next
  full $W_-$ block and use its output as the next positive start.
  This gives $d+O(d^2)$.

For detail, a complete block can overshoot $1/r$ by at most $O(d)$:
at any start above $1/r+Cd$ the prefix test forces departure
for a fixed sufficiently large $C$, and the preceding increment
is $O(d)$. Within this range the nonboundary indices have strict
margins, and the sign at $j_*$ is the first possible change
when the start is positive. When crossing below zero the lower
bound in (2) gives the backward alternative. If a departure
never occurs the word is periodic. We may therefore reset to
an infinite succession of positive starts in $(0,d+O(d^2)]$.
A segment with $n$ complete positive blocks has duration $rn+j_*$
or $rn+r$ respectively. The type and $n$ specify every bit of
the intervening physical word.

## 4. The range $r\le23$

After a backward segment, the next segment must be forward.
Indeed the reset value $d+O(d^2)$ exceeds $\theta d$ by a fixed
multiple of $d$. Formula (2) gives strict increase with increment
at least a fixed multiple of $d^2$ from there to the upper boundary.
Every forward segment from any allowed reset requires
\[
            n\ \ge\
 n_{\min}=\frac{\log(1/(rd))-O(d)}{rd+O(d^2)}
\]
complete positive blocks. In fact, by positivity of $\theta$,
(2) gives $T_+(z)\le(1+rd+C d^2)z$ for $z>0$. Compare the reset
upper bound with the departure start $1/r+O(d)$.

Localize as in [the rational volume proof](RATIONAL-SWITCH-RETURN.md#5-pullback-volume-at-the-actual-fixed-step).
For each localization choose rational ratio and determinant
bounds $a_*,b_*$ equal to $1-d+O(d^2)$ with the appropriate
strict slack. Set $w_*=a_*^3/b_*=\exp(-2d+O(d^2))$.
Weight each physical word by $w_*$ to the power of its length.
The total weights of possible forward and backward segments are
at most
\[
 S_F\le\frac{w_*^{r n_{\min}}}{1-w_*^r}
            \le (1+o(1))rd/2,\qquad
 S_B\le\frac1{1-w_*^r}=(1+o(1))/(2rd).
\]
Here $d\log(1/d)\to0$ absorbs the exponent errors. The number
$n_{\min}$ can be rounded down to an integer at the same cost.
Group segments through the next forward departure. Either one
forward segment or one backward and one forward segment occurs.
Their combined weight is at most $(1+S_B)S_F\le1/4+o(1)<1$.
Localize also by the integer lower bound on $n$ for forward
segments. For $m'$ groups sum the inverse-volume bounds over
all finite words. The terminal tube costs $O(a_*^{3N})$ for
total length $N$ by the geometric future displacements, with
a uniform constant on the localization. The inverse cost is at
most $b_*^{-N}$. The geometric bound on the summed weights
tends to zero, proving nullity by countable localization.

## 5. The range $r\ge25$

Every late reset is now below $\theta d$ by a fixed multiple
of $d$, so the positive block decreases by at least a fixed
multiple of $d^2$ until it crosses below zero. Thus every
segment is backward. Take starts just after the negative
block. They have $x=d+O(d^2)$. There are between $c/d$ and
$C/d$ positive blocks between negative blocks for some
$c,C>0$, by the lower and upper decrement bounds. The resulting
thin return interval requires greater accuracy.

### A common second coordinate for block starts

For each prescribed $r$-block drop the actual time errors from
the two-coordinate recursion
\[
 (x,y)\longmapsto
 \left(\frac{x+c}{R},\frac{y-h}{R}\right),\qquad
 R=1-Q-hy+k^2cx .
\]
Use the letter $c$ for the fixed translation at each constituent
step. Denote the two block maps by $(F_\pm,G_\pm)$. The actual
block errors can be taken below $d^5$ by advancing along the
tail for each fixed step and limit. On $x=O(d)$,
$y-y_*=O(d^2)$ at a block start, we have for both words
\[
 \partial_xG_\pm=O(d^3),\qquad
 \partial_yG_\pm=1+r(d+h y_0)+O(d^2),\qquad
 G_\pm(0,y_*)-y_*=O(d^3).                                 \tag{3}
\]
Indeed intermediate $x$ stays bounded and $y=y_*+O(d^2)$
by (1) in the rational proof and $h=d_0 y_0$. In one step
$\partial_x y'=-k^2c y_*+O(d^3)$, $\partial_y y'=1+d+h y_0+O(d^2)$,
$\partial_y x'=O(d)$ and $\partial_x x'=1+d+O(d^2)$.
The leading cross terms in $\partial_x G$ cancel since
$\sum c=0$ on both words. The last estimate follows by summing
the centered difference identity of the rational proof across
the fixed block. The leading $k^2$ differences of its polynomial
$F$ telescope up to $O(d^3)$ since both unperturbed words return
to zero. Equivalently, $\sum c_jv_{j-1}=-r\alpha(1-\alpha)/2$
on either word, by summing differences of squares.

Choose the common center
\[
 Y=y_*-\frac{G_+(0,y_*)-y_*}{r(d+h y_0)}=y_*+O(d^2).
\]
Equation (3) shows $G_+(x,Y)-Y=O(d^4)$, whereas for the negative
word the bound is $O(d^3)$. For $e=y-Y$ at block starts the map
therefore gives $e'=\lambda_i e+\epsilon_i$ with
$\lambda_i\ge1+rd/2$, and error $O(d^4)$ except for $O(d^3)$
at each negative block. Solve backwards along the bounded tail.
The regular errors sum to $O(d^3)$, and negative blocks are
separated by at least $c/d$ blocks, so their weights also sum
to a bounded geometric series. Thus $y=Y+O(d^3)$ at every late
block start. Since $\partial_y F_\pm=O(d)$, the scalar maps
\[
                      L_\pm(z)=F_\pm(z,Y)
\]
track individual blocks to error $O(d^4)$, uniformly for the
actual reset process. Formula (2) applies also to the unguarded
continuation $L_+$ at $O(d)$ arguments: starting from $Y$ the
intermediate $y$ values remain $y_*+O(d^2)$ through the fixed
word by (3)'s one-step estimates. Both derivatives are $1+rd+O(d^2)$.

### Inducing at the negative block

Now use the negative starts $z$ immediately before $W_-$.
By (2) and the preceding positive start they lie in
$[-r\theta d^2-O(d^3),0)$. A return uses one negative block
then $n$ positive blocks. From (2) the positive starts in units
of $d$ start at $1+O(d)$ and satisfy
\[
       v_{i+1}=v_i+rd(v_i-\theta)+O(d^2).
\]
On the $O(1/d)$ time scale this gives
$v_i=\theta+(1-\theta)e^{rdi}+O(d)$, including the next
negative start. Hence
\[
 M=\theta/(\theta-1),\qquad
 N_0=\left\lfloor\frac{\log M}{rd}\right\rfloor,\qquad
                       n=N_0+O(1).
\]
For fixed $r$, $M$ stays in a compact subinterval of $(1,\infty)$.

Write $B_n=L_+^n\circ L_-$ with superscript denoting iteration.
Accumulating the $O(d^4)$ errors over $O(1/d)$ steps gives
$\widehat z=B_n(z)+O(d^3)$ for the next negative start. The
word extensions at arguments between $z$ and zero stay within
$O(d^2)$ of the actual orbit, by the derivative bounds and
finite-time error sum. The bounded number of extra iterations
needed for $N_0$ also stay in the $O(d)$ region. Thus
$B_n'=M+O(d)$ there on the starting interval. Changing $n$ by
one near $N_0$ changes $B_n(0)$ by $-r\theta d^2+O(d^3)$
by (2), since the final arguments are $O(d^2)$. Set
$u=-z/(r\theta d^2)$. We obtain
\[
 \widehat u=M u+\gamma+(n-N_0)+O(d),\qquad
 \gamma=-B_{N_0}(0)/(r\theta d^2)=O(1),\qquad
             0\le u,\widehat u\le1+O(d).                    \tag{4}
\]
The integer choice again determines the full physical word.
Here $M$ need not be rational.

### Weak words for arbitrary real slopes modulo one

For $M>1$, $\gamma\in\mathbb R$, the number of length-$j$ integer
words of $u'=Mu+\gamma+a$ with $u,u'\in[0,1]$ and both endpoints
allowed has exponential rate at most $M$. Strict words obey the
cut-spacing bound of [the rational proof, §4](RATIONAL-SWITCH-RETURN.md#4-weak-words-in-the-induced-map).
After the first endpoint visit there are only the two endpoint
excursions. If at most one returns, the count from an endpoint
is at most linear. Otherwise take the orbit of 0 until the first
endpoint hit, choosing 0 then, and the corresponding orbit of 1
choosing 1 then. These are simple cycles of lengths $l_0,l_1$.
There is no earlier repeated interior point by determinism away
from cuts.

Use the ordered union of these two finite cycles including 0 and 1.
Follow the gap immediately right of each point of the 0 cycle
and the gap immediately left of each point of the 1 cycle.
Each tracked gap has a subinterval mapping onto the next gap
by a single affine branch **adjacent to the tracked endpoint**.
Indeed at the starting endpoint take the lift into $[0,1]$
consistent with the indicated side. Its image reaches the other
end of the target gap before an interior wrap can stop it:
if there is a wrap the image reaches 1 or 0 on that side,
and if there is none the other endpoint image belongs to the
ordered set. This remains true if that other endpoint itself
is a cut, since both 0 and 1 are included.

The two simple gap cycles share a gap, by taking the predecessor
of the least point in the 1 cycle. Follow them from a common gap
until the first difference in successor **or integer lift**.
Such a difference exists. If all edges agreed, each common gap
would use the same affine lift at its two ends, mapping the whole
gap onto a single successor. Strict expansion forbids that around
a cycle. At the first divergence the two inverse intervals have
disjoint interiors by the different gaps or lifts. Pull back the
common gap around each full cycle as in [the real-line argument](WEAK-RETURNS-AND-CURVATURE.md).
This gives $M^{-l_0}+M^{-l_1}\le1$. The renewal count from
each cut and summation over the first cut now prove the bound
as in that argument.

Apply the finite-block transfer of §5 of the rational proof to
(4), covering a compact rectangle of slopes and phases.
At each reference pair choose $j$ with weak count $V_j<M^{2j}$.
The list contains every nearby late block for small enough errors
by compactness of positions and boundedness of integer labels.
Each return now lasts $r(n+1)=(\log M)/d+O(1)$ steps, so its
inverse-volume factor including terminal tube shrinkage is at most
$M^{-2}\exp(O(d))$. Choose neighborhoods with strict slack before
taking a finite subcover. For each localization fix also an integer
lower bound for the physical return length, namely $r(N_0-C+1)$
with a common integer $C$. As in the rational proof the word
bounds imply nullity. This finishes the central odd case.

## 6. Zero slopes and the probability consequence

The two endpoints $\alpha=0,1$ in the single-gate hypotheses also
have null basin. Work with the **original** gate $z=X\cdot u$.
As in [the integrated update](L6-NINE-TENTHS.md#1-the-ray-and-the-ratios),
\[
 z'=z+\eta A X\cdot k_j-\eta A^2 X\cdot V_i
\]
with $X\cdot V_i>0$ bounded on the tail. When the off slope is
zero, the off side is absorbing. When the on slope is zero,
apply the earlier curvature theorem for $Q\ge1/4$. On the
remaining range the bound $D/A\le\sqrt3$ in §2 of the rational
proof still holds: it used only the weak slope signs and $w\ne0$.
On the on side $A'/A=1-Q_i-hD/A$ is therefore at least $1/2$
eventually for sufficiently small steps. At a late exit the off
deficit is $O(A^2)$, measured also using the new magnitude by
this ratio bound. The next off update has strictly positive linear
coefficient and returns to the on side with a gate at least
$c\eta A_{\rm off}$ for some fixed $c>0$. At all sufficiently
late times $A'/A\le1-Q$ by transverse drift, and $Q>0$ since a
training input is strictly active at the nonzero limit. Future
quadratic decreases sum to $O(\eta A_{\rm off}^2/(1-(1-Q)^2))$,
which is smaller than the restored positive gate on a sufficiently
late tail at that fixed $Q$. There is no further exit. This
contradicts recurrence.

**Consequence.** At lengths five and six, width one and **every
fixed rational** $0<\varepsilon\le1$, for sufficiently small fixed
positive step and every $\sigma>0$,
\[
 \lim_{k\to\infty}\Pr(f_k(X_{\rm probe})>0)
  =\sum_{j\ge0}\Pr(\text{first training death at }j,\
                           f_j(X_{\rm probe})>0).            \tag{5}
\]
Here $X_{\rm probe}=(1,3,0)$. In particular the positive-probe
indicator is almost surely eventually zero on the entire
never-dead event. This statement concerns the strict verdict.
It does not say all bounded survivors or all sign reversals have
probability zero.

Indeed [the length-five and length-six reduction](L56-SELECTION-REDUCTION.md)
leaves only the positive bounded switching term to exclude.
The complete list of its single-gate candidates is below.
Each row has $X=(1,p,c)$ with $c<p$, and gives
$\alpha=(a/\varepsilon+b)/m_X$ with $m_X=\|X\|^2$ and
$J$ the number of strictly active inputs. The last row includes
also the multiple tie at $9/10$ on the side specified below.

| Length | $(p,c)$ | Diversity interval | $a$ | $b$ | $m_X$ | $J$ |
|---|---|---|---:|---:|---:|---:|
| 5 | $(2,1)$ | $[125/132,125/129]$ | 250 | -258 | 6 | 20 |
| 5 | $(5,4)$ | $[235/298,235/256]$ | 235 | -256 | 42 | 21 |
| 6 | $(2,1)$ | $[216/227,27/28]$ | 432 | -448 | 6 | 31 |
| 6 | $(5,4)$ | $[75/137,75/116]$ | 150 | -232 | 42 | 26 |
| 6 | $(6,4)$ | $[50/111,15/28]$ | 150 | -280 | 53 | 28 |
| 6 | $(6,5)$ | $[24/25,1]$ | 960 | -938 | 62 | 33 |
| 6 | $(6,5)$ | $[666/755,9/10]$ | 666 | -693 | 62 | 32 |

For the final right endpoint, take the [two-gate table](L6-NINE-TENTHS.md)
with the positive gate eventually off. The other gate has projections
$141,-45$ giving $\alpha=47/62$. Compute the strict count separately
at this endpoint, where the other gate ties. For the single ties
let $v=(0,-1,1)$. Then $w=k_0-\alpha\omega_X X/2$ satisfies
$v\cdot w\ge J\omega_X/2$ because $v\cdot X<0$ and $\omega_X$
is a minimum weight. Hence $k/h\le\sqrt{2m_X}/J<1/2$.
All fractions are rational at each rational diversity, including
overlapping intervals. Apply §1, the [noncentral rational result](RATIONAL-SWITCH-RETURN.md),
the [symmetric result](SYMMETRIC-SWITCH-RETURN.md) or the endpoint
proof to each of the finitely many possibilities. This proves (5)
without asserting a uniform step over all rational diversities.
Outside the listed intervals (5) was already known for arbitrary real
diversities. Inside them an irrational slope is not covered here.

## Verification

A separate AI context reviewed the contraction, the second center,
weak integer lifts and the probability application. Run
`python -B verify_o8_odd_returns.py` with assertions enabled.
It checks exact coefficients through odd denominator 501 and all
seven data ratios. The floating-point tests exercise the weight
limit and the normalized scalar continuation. They do not certify
infinite trajectories or establish the asymptotic estimates.
