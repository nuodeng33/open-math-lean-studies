# O8 — a uniform two-survivor verdict down to zero overlap

Take any initial finite width, $R>0$ and one of the intervals
\[
 L=4,\quad 0<\varepsilon<28/55,\qquad
 L=5,\quad 0<\varepsilon<110/239,\qquad
 L=6,\quad 0<\varepsilon<16/37.
\]
Consider the event that exactly two units survive and their
rectified training activations are eventually bounded by $R$.
Use an absolutely continuous initialization and the original
fixed-step simultaneous update.

**Theorem.** For all sufficiently small fixed positive steps
depending only on the data, width and $R$, the strict probe
verdict is almost surely eventually constant on this event.
At lengths four and six the event is null. At length five,
off a null set on this event, both live readouts are eventually
negative and both limiting probe gates strictly positive. Thus
the live contribution tends to zero from below. The eventual
verdict is one precisely when the sum of the frozen probe
contributions is positive.

There is no overlap threshold. In particular a union over
trajectories with arbitrarily small positive limiting overlap
is covered at the **same** step. No uniform claim in $R$ is made.

## 1. Notation and the dominant row

Use [convergence under an activation cap](VANISHING-ACTIVATION-ROWS.md)
and the notation of
[the zero-overlap argument](ZERO-OVERLAP-BOUNDED-PAIR.md).
Write $z_{ji,*}$ for the limiting rectified training gates,
$C_j=\sum_i\omega_i z_{ji,*}^2/4$ and
\[
              c=\tfrac14\sum_i\omega_i z_{1i,*}z_{2i,*}.
\]
The case $c=0$ has been proved separately. Assume $c>0$.
Each strict set is nonempty. Write $v_j=u_j-u_{j,*}$,
$s_j=\|(a_j,v_j)\|$, $A_j=|a_j|$, $r^2=s_1^2+s_2^2$ and $H_j$
for the strict linear and tied rectified part of the half-gradient
potential of that row. Use $i$ for time as well when unambiguous.
In estimates below $C$ and positive lower bounds denoted by
$k$ can change from line to line. Unless stated otherwise they
are independent of $c$ and the sufficiently small step.
Tail starts may depend on both.

The geometric estimate $r_{n+l}\le C e^{-k\eta l}r_n$ of §1 of
the zero-overlap argument required no disjointness. Likewise on
a tail at every time with $s_j\ge r/2$,
\[
 A_j\ge k r,\quad \operatorname{sgn}(a_j)H_j(v_j)\le-k r,
                  \qquad 0<a'_j/a_j\le1-k\eta.                \tag{1}
\]
To see this use [the angular proof](BOUNDED-ANGULAR-MODES.md)
with the full unoriented Gram matrix. In a limiting critical
direction of unit norm the hidden relation is unchanged,
$-\gamma v_j=a_j\bar h_j$ with $\gamma$ bounded above and
away from zero. The compatible averaged half-gradient is
bounded above, and bounded away from zero by strict separation
on a nonempty strict set. Thus a dominant row has nonzero
readout with a uniform lower bound and
$a_jH_j(v_j)=-a_j^2\|\bar h_j\|^2/\gamma$. The **full** limiting
readout velocity, including the cross term, is $-\gamma a_j$.
The compactness contradiction of §1 of the zero-overlap proof
therefore gives (1), allowing $c$ to decrease to zero. All
limits used in this argument involve bounded rectified gates,
fixed gate classes along a subsequence and displacements from
the hidden limits. The actual hidden limits can be unbounded
over the family. We also have $r'/r=1+O(\eta)$ by the local
expansion.

## 2. Reversals cannot persist at positive overlap

By (1) at most one row can reverse on a late step. Infinitely
many reversals would give infinitely many transitions to
agreement of the two readout signs. Pass to such transitions
$n$ on row 1, orienting by row 2 so $a_n<0<a_{n+1}$ for the
oriented readout $a$ of row 1. Use the same orientation on
$H_1$ and labels. Let $t$ be the first time after $n$ when
$s_1>s_2$, or infinity, and $m$ the earlier of $t$ and the
next pre-step reversal of row 1. At time $n$, $s_1<r/2$ by
(1), so $t>n+1$ by the increment bounds. Row 2 keeps its
sign and $A_2$ contracts by (1) through the step into $m$.

In (4) of the zero-overlap note the exact formula during this
excursion is
\[
         (a'-a)/\eta=H_1(v_1)-c_i a-B_i+E_i,\qquad
   0\le c_i\le C,\quad |E_i|\le C r_i^2,\quad
         B_i=c A_{2,i}+O(r_i^2).
\]
Here $B_i=\sum_l\omega_l z_{1l,*}\tanh(A_{2,i} z_{2l,i}/2)/2$
as there. At each step before $m$ the last approximation and
(1) give $B_i-B_{i+1}\ge k c\eta r_i$ after taking a late
tail with $r_i$ sufficiently small compared with $c\eta$.
This is a tail choice for a fixed positive overlap, not a
step restriction.

Now use the [agreeing excursion inequality](ZERO-OVERLAP-BOUNDED-PAIR.md#the-agreeing-excursion).
Its hypotheses are the oriented update, a nonincreasing
$B_i$, a strict-set separator bound, and
$H_1(v_{1,m})-B_m\le\sup|E_i|$ at the end. This last bound
follows at the next reversal by the update, at $t$ from (1)
for row 1, or at infinity by convergence. The entry and exit
inequalities and positive-excursion drift (9)–(10) there give
\[
                  k c\eta r_n\le B_n-B_{n+1}\le C r_n^2 .
\]
This is impossible for arbitrarily late $n$. Both signs
therefore stabilize. We did not need a lower bound on a
nondominant readout at the reversal.

## 3. Two individual scales

Apply the [fixed-sign classification](TWO-BOUNDED-OVERLAP.md#1-classification-before-volume-estimates),
initially retaining the exceptional zero slope at length five.
It uses balance, sign stabilization and the half-gradient
limits, without relative scale assumptions before eliminating
that slope. Put $\chi=\operatorname{sgn}(a_1a_2)$. For each
row use the oriented limiting gradient $w_j$ for a fixed mask.
On a changing row write the two oriented gradients as
$w_j+\tau_j c_{Z_j} e_j$ with $w_j\perp e_j$,
$Z_j=e_j\cdot v_j$, $c_{Z_j}=\alpha_j-\mathbf1_{\{Z_j>0\}}$.
Here $0<\alpha_j\le1$, including the exceptional $\alpha_j=1$,
and $e_j$ is the unit normal. Set $b_j=\|w_j\|$,
$D_j=-w_j\cdot v_j/b_j$. Omit every normal term on a fixed row.
The $b_j$ are bounded above and away from zero by the finite
data. With $\ell$ denoting the other row,
\[
\begin{split}
 D'_j-D_j&=-\eta A_j(b_j+O(r)),\\
 Z'_j-Z_j&=\eta A_j(\tau_j c_{Z_j}+O(r)),\\
 (A'_j-A_j)/\eta&=-C_j A_j-b_j D_j+\tau_j c_{Z_j}Z_j
                         -\chi c A_\ell+O(r^2).               \tag{2}
\end{split}
\]
Since $v_j\to0$, summation shows
$D_j\asymp\eta\sum_{l\ge i} A_{j,l}>0$ and
$\|v_j\|\le C D_j$. In particular $s_j\asymp A_j+D_j$.

We claim uniformly on sufficiently late tails that
\[
                   A_j\ge k(s_j+c r).                        \tag{3}
\]
Suppose otherwise and take steps tending to zero with
arbitrarily late centers at which the ratio tends to zero.
Take $r/c$ arbitrarily small at the centers and on any fixed
two-sided time window there. Put $P=s_j+c r$. The increments
of $s_j$ are bounded in absolute value by $C\eta P$ by (2)
and the hidden update. Hence $P'/P=1+O(\eta)$.

Scale the central window by the central value $P_0$ and use
time spacing $\eta$. Pass to uniform limits on a short fixed
two-sided interval for $(A_j,D_j,Z_j,c A_\ell)/P_0$,
written $(A,D,Z,J)$. Indeed these interpolants are bounded
and uniformly Lipschitz by (2) and the joint increment bound.
Also $r^2/P_0$ tends uniformly to zero. Pass to converging
coefficients and one mask class. At the center $A(0)=0$.
The other row dominates on a common short window. To check
this, (1) prevents $s_j\ge r/2$ at these centers since
$P\le (1+C)r$. Hence $s_\ell\ge\sqrt3 r/2$, and the
$O(\eta r)$ increments give $s_\ell\ge r/2$ on a common
short window. In particular $D(0)+J(0)>0$ by (1).
The limits satisfy
\[
  \dot A=-C_j A-b_j D+\tau_j c_Z Z-\chi J,\quad
  \dot D=-b_j A,\quad |\dot Z|\le C A,\quad
                    J(t')\le e^{-k(t'-t)}J(t)\ (t'\ge t).
\]
The right side for $A$ is continuous, since $c_Z Z$ is
Lipschitz even across a switch. At the nonnegative interior
minimum $\dot A(0)=0$. Since $c_Z Z\le0$, this forces
$J(0)>0$ and $\chi=-1$. But $A(t)=o(t)$ as $t\downarrow0$,
and the variations of $D,Z$ are $o(t)$. The strict decrease
of $J$ now gives $\dot A(t)\le -kJ(0)t/2$ for small positive
$t$, impossible. This proves (3).

Thus $A'_j/A_j=1+O(\eta)$, and since $D_j$ dominates the sum
of future readouts over an interval of order $1/\eta$ steps,
$D_j\ge k A_j$. Consequently
\[
     D_j\asymp A_j,\qquad c A_\ell\le C A_j,\qquad
     A_{j,i+l}\le C e^{-k\eta l}A_{j,i}.                      \tag{4}
\]
For the last assertion use the contraction of $D_j$ in (2).
The exceptional $\alpha_j=1$ is excluded as in §4 of
[the zero-overlap proof](ZERO-OVERLAP-BOUNDED-PAIR.md).
An exit into the negative side undershoots by $O(\eta A_j r)$,
the next step restores at least $k\eta A_j$, and all later
adverse motion is at most $C\sup_{l\ge i}r_l D_j=o_i(A_j)$
at fixed step. For the remaining fractions the normalized
coordinate $x_j=Z_j/(\eta\tau_j A_j)$ eventually satisfies
$|x_j|\le2$ and
$x_j\in[\alpha_j-1-O(\eta),\alpha_j+O(\eta)]$, by a crossing
and subsequent noncrossing steps as in the rational proof.

## 4. A componentwise mode estimate without a gap between decay rates

Here and below first treat $0<c\le c_0$ for a sufficiently
small fixed $c_0$. The larger overlaps are covered in §7.
Use blocks $Y_j=(A_j,D_j)$ of two comparable positive entries.
At block times let $Y=(Y_1,Y_2)$ satisfy
\[
     Y_+=P Y+e,\qquad \|e_j\|\le C\theta\epsilon A_j,\qquad
                         0<\theta\le\theta_0,                 \tag{5}
\]
with (4) at the block times, replacing $\eta$ by $\theta$.
Here $\epsilon$ is small. The symmetric matrix $P$ is
constant on the sequence. In each diagonal block the smaller
and larger eigenvalues equal $1-\theta a_j^*$ and
$1+\theta d_j^*$ respectively with $a_j^*,d_j^*$ uniformly
bounded above and away from zero. The smaller eigenvector
is chosen unit with both entries uniformly positive.
Cross blocks have norm at most $C\theta c$ and the product
of the cross block between the two smaller eigenvectors
has sign $-\chi$ and magnitude at least $k\theta c$.

**Lemma.** There exists a common constant $l$ with
$1-l\asymp\theta$ such that eventually
\[
   \|(PY)_j-lY_j\|+\|Y_{j,+}-lY_j\|
                          \le C\theta\epsilon A_j.             \tag{6}
\]
All constants are uniform in $c$. Even when $c$ is much smaller
than $\epsilon$ there is no division of the error by $c$.

Use the two orthonormal eigenbases within the blocks and reorder
by their smaller and larger coordinates $t,u$ respectively.
Thus $t_j\asymp A_j$, $|u_j|\le C t_j$. Write
\[
                 (P-I)/\theta=
             \begin{pmatrix}S&H\\ H^\top&U\end{pmatrix}.
\]
The diagonals of $S,U$ are $-a_j^*,d_j^*$, their off-diagonals
are $O(c)$, $S_{12}=-\chi\,\Theta(c)$ and $H=O(c)$.
There is an invariant graph $u=Tt$ with $\|T\|\le Cc$.
Indeed solve
\[
 U_d T-T S_d=-H^\top-(U-U_d)T+T(S-S_d)+THT
\]
with subscript $d$ denoting the diagonal. The left operator
has a uniformly bounded inverse by entrywise division by
$d_i^*+a_j^*$. The right side after this inverse maps a ball
of sufficiently large fixed radius times $c$ into itself
and is a contraction there for small $c_0$. This proves the
claim without a gap within either pair of eigenvalues.

For $W=u-Tt$ the recurrence is
\[
     W_+=Q W+\tilde e,\qquad Q=I+\theta(U-TH),\qquad
             |\tilde e_j|\le C\theta\epsilon t_j .
\]
Here and subsequently a cross coefficient $O(c)$ preserves
componentwise bounds because $c t_\ell\le C t_j$. Inverse
powers of $Q$ have norm at most $C e^{-k\theta n}$ at exponent
$n$, by the positive symmetric part of $U-TH$. Their
off-diagonal entries are $O(c e^{-k'\theta n})$. Indeed
subtract the corresponding powers for $I+\theta U_d$
by telescoping, using an $O(\theta c)$ one-step difference
and decreasing the decay exponent to absorb $n\theta$.
Solving the recurrence backwards with (4) gives
$|W_j|\le C\epsilon t_j$ by a geometric sum.

The reduced equation now has the form
\[
  t_{j,+}/t_j=1-\theta h_j+O(\theta\epsilon),\qquad
  h_1=d_1+\chi k_1 z,\quad h_2=d_2+\chi k_2/z,\quad z=t_2/t_1.
\]
Here the generator is $S+HT$, so $d_j=a_j^*+O(c^2)$ and both
$k_j$ are positive of order $c$. Both $h_j$ are bounded by (4).
The positive ratio $z$ stays in $[c/C,C/c]$. Write $f=h_1-h_2$,
which has a unique positive root $z_*$ and is strictly increasing
for $\chi=1$ and decreasing for $\chi=-1$.

We justify the uniform late estimate $|f(z)|\le C\epsilon$.
The upper and lower comparison updates for $z$ are
\[
 z\ \longmapsto\
 \frac{(1-\theta d_2\pm C\theta\epsilon)z-\chi\theta k_2}
      {1-\theta d_1\mp C\theta\epsilon-\chi\theta k_1 z}.
\]
They are increasing on the allowed interval, since the denominators
are bounded away from zero and the fractional linear determinants
are positive at small $\theta$. Outside $|f|\le K\epsilon$,
for sufficiently large fixed $K$, the ratio increases for
$f>0$ by a factor at least $1+k\theta\epsilon$, or decreases
for $f<0$ by a factor at most $1-k\theta\epsilon$.
When $f$ is increasing either exterior region persists and
contradicts boundedness at the fixed positive $c$. When $f$
is decreasing the band is trapping by monotonicity of the
comparison maps at its two boundaries. A trajectory outside
must enter, since otherwise geometric drift is impossible
indefinitely. The same comparisons work at any boundary inside
the permitted range when the other is outside. This proves
the estimate.

Now $h_1,h_2$ move in opposite directions as $z$ varies,
so each is within $C\epsilon$ of the common value $d_*$ at
$z_*$. This value is positive and bounded away from zero:
it is the smaller or larger eigenvalue of the two by two
matrix with diagonal $d_1,d_2$ and off-diagonals
$\chi k_1,\chi k_2$, uniformly close to positive diagonal
entries for small $c_0$. Set $l=1-\theta d_*$.
This proves the required bound on $t_+-lt$. For $u$ use
$u=Tt+W$ and $W_+-lW=(Q-lI)W+\tilde e$ with off-diagonal
entries $O(\theta c)$. Returning to the original coordinates
and subtracting the error proves (6).

## 5. Nonsymmetric rational switching

Take the noncentral and odd cases of the
[coupled rational proof](COUPLED-RATIONAL-RETURNS.md).
As there one can reverse a normal and exchange its sides.
Let $q=(1,0)^\top$, $L_j=\left(\begin{smallmatrix}
-C_j&-b_j\\ -b_j&0\end{smallmatrix}\right)$ and let $L_*$
have these diagonal blocks and cross blocks $-\chi c q q^\top$.
Use the diagonal change in §2 of that proof,
\[
 \widehat Y_j=(I-\eta^2\tau_j^2 F_j(x_j)q q^\top)Y_j,\quad
 F_j(x)=(x^2-(2\alpha_j-1)x)/2,\quad
 \nu_j=\alpha_j(1-\alpha_j)/2 .
\]
Suppress the correction on fixed rows. We have
\[
 \widehat Y_+=P\widehat Y+e,\qquad
 P=I+\eta L_*-\eta^2\operatorname{diag}_j(\tau_j^2\nu_j q q^\top),
                      \qquad \|e_j\|\le C\eta^3 A_j.           \tag{7}
\]
Indeed $x_j'=x_j+c_{Z_j}+O(\eta)$ by (2)–(4), so
$c_{Z_j}x_j=F_j(x_j')-F_j(x_j)-\nu_j+O(\eta)$.
Every cross term in the change of coordinates has a factor
$c$ and hence the required componentwise size by (4).
Take $r^2/A_j\le\eta^3$ on the tail, possible by (3) for
each fixed $c>0$, and $r\le\eta^3$ for the normal errors.

Apply (6) with $\theta=\eta,\epsilon=\eta^2$. The diagonal
blocks have the required positive smaller eigenvectors because
$b_j$ is bounded away from zero. Undoing the diagonal change,
with $\delta=1-l\asymp\eta$, gives
\[
 A'_j/A_j=1-\delta+\eta^2\tau_j^2(\nu_j+c_{Z_j}x_j)+O(\eta^3).
\]
This gives exactly the scalar normal equation (3) of the
coupled rational proof and its common decay rate for all
rows. The physical word counts there and the hidden-slice
volume comparison apply without further use of the gap.
At lengths four and six each changing row costs at most
$(1+\xi)\delta$ in logarithmic word rate and gives two
hidden constraints, while a fixed row gives one constraint.
For the length-five $2/3$ row with a fixed companion the
cost is at most $(2+\xi)\delta$ against three constraints.
Use a small fixed $\xi>0$ and widths $\exp(-\delta+O(\eta^2))$
per step by the ratios and (4). The $O(\eta^2)$ logarithmic
cost of the inverse slice is absorbed in each case.

## 6. One symmetric gate with fixed companion

It remains to exclude the length-five $1/2$ case with a
fixed companion. Number the changing row first. Use the
[dyadic words and products](COUPLED-SYMMETRIC-RETURN.md#3-dyadic-translations-in-the-selected-mode).
For $N=2^j$, $\theta_N=N\eta\le\theta_0$, write the product
at sign $\sigma$ as
\[
   \begin{pmatrix}P_N&\sigma a_N\\
                   \sigma b_N^\top&d_N\end{pmatrix},\quad
   P_1=I+\eta L_*,\quad a_1=b_1=-\eta\tau_1(q,0)/2,\quad d_1=1 .
\]
The letters $a_N,b_N$ here are product columns. As in that
proof $P_N$ is symmetric, $a_N=\pm b_N$ and
\[
 P_{2N}=P_N^2-a_N b_N^\top,\quad d_{2N}=d_N^2-b_N^\top a_N,\quad
                    b_{2N}^\top=b_N^\top(d_N I-P_N).           \tag{8}
\]

Use a weighted column bound $F_N$ so that
$\|b_N^{(1)}\|\le F_N,\ \|b_N^{(2)}\|\le c F_N$ for the two
row blocks. We can take $F_1=\eta\tau_1/2$ and
$F_{2N}=K_1\theta_N F_N$ with fixed $K_1$, and have
\[
  \|P_N-P_1^N\|+|d_N-1|\le C\eta\theta_N .
\]
For the column recursion note that diagonal differences of the
product from identity are $O(\theta_N)$ and its cross blocks
are $O(c\theta_N)$. Indeed conjugate the one-step matrices by
scaling the second block by $1/c$, leaving the first block and
scalar normal unchanged. Each is still $I+O(\eta)$, so the
products differ from identity by $O(\theta_N)$. Symmetry
supplies the transposed cross bound. Now (8) gives the asserted
column bounds. The error estimate follows as in (6) of the
dyadic proof by summing squared column errors over levels. Also
\[
     (P_N)_{12}=-\chi c\theta_N q q^\top+O(c\theta_N^2).
\]
Indeed for the conjugated products all terms beyond degree
one in the increments are $O(\theta_N^2)$. Use the $(2,1)$
block and symmetry. Likewise the diagonal blocks equal
$I+\theta_N L_j+O(\theta_N^2)$. Hence all matrix hypotheses
of §4 hold uniformly on these levels for small cutoff.

Suppose the word is assembled from level $N$ blocks on a tail.
At their starts the equations are
\[
       Y_+=P_N Y+\sigma a_N Z+o_i(A_1),\qquad
       Z_+=d_N Z+\sigma b_N^\top Y+o_i(A_1),                  \tag{9}
\]
where $Z=Z_1$. The first error is small also relative to
$A_2$. The time errors are quadratic in $r$ through each
fixed product and (3) holds at fixed $c,\eta>0$.
There are finitely many levels for this step. At level one
$|Z|\le C F_1 A_1$ by §3. At $N\ge2$ use
$|b_N^\top Y|\le C F_N A_1$ by (4). Solving the last equation
backwards gives $|Z|\le C F_N A_1/\theta_N$ as in the dyadic
proof, since $d_N^{-1}\le e^{C\eta\theta_N}$ and (4) bounds
the future by a decaying geometric sequence. Consequently (5)
holds at this level with
\[
 \theta=\theta_N,\qquad
 \epsilon_1=\eta,\qquad \epsilon_N=F_N^2/\theta_N^2\quad(N\ge2).
\]
For the second block use $c A_1\le C A_2$. The lemma yields
(6) with $l_N$ and $1-l_N\asymp\theta_N$.

Normalize by the **actual time-dependent translation**
$T_N(i)=-b_N^\top Y_i$ at a block start. We claim eventually
\[
          T_N(i)>0,\qquad F_N A_{1,i}/T_N(i)\le H^j .          \tag{10}
\]
It holds identically at $N=1$. From (8) and (6),
\[
 T_{2N}(i)=(d_N-l_N)T_N(i)
                  +O(F_N\theta_N\epsilon_N A_{1,i}).
\]
Here $d_N-l_N\ge k\theta_N$ uniformly and (4) controls the
second block of the error. Use only starts shared with the
doubled alignment after it is attained. Take
$H\ge\max(2,2K_1/k)$ and decrease $\theta_0$ so that
$H(K_1\theta_0)^2<1/2$. The first doubling gives
$F_N\le C\eta^2(K_1\theta_0)^{j-1}$ for $j\ge1$.
Thus $H^j\epsilon_N=O(\eta^2)$ for $N\ge2$, and the relative
error is small also at $N=1$. This proves (10) inductively.

By (6) on the actual block starts and (10),
\[
 \frac{T_N(i+N)}{T_N(i)}
      =l_N+O(H^j\theta_N\epsilon_N)=l_1^N+O(\eta\theta_N).
\]
Indeed the base ratio $A_{1,i+1}/A_{1,i}=l_1+O(\eta^2)$
gives $l_1^N+O(\eta\theta_N)$ on multiplication, and on block
starts this same ratio over $N$ steps is
$l_N+O(\theta_N\epsilon_N)$. No comparison of eigenvectors
at different levels is used.

Put $x=Z/T_N(i)$, $\beta_N=l_1^{-N}$. The sign at the block
start is exactly $\sigma=\operatorname{sgn}x$. The jump in
(9) divided by $T_N(i)$ is exactly $-\sigma$. Take its
time error at most $\eta^2 T_N(i)$ by late reset, possible
by (10) for the finite list of levels at fixed step. We obtain
\[
 x_+=\frac{d_N x-\sigma+O(\eta^2)}
                 {\beta_N^{-1}+O(\eta\theta_N)},\qquad
 x_+=\beta_N(x-\sigma)+O(\eta\theta_N)\quad (|x|\le3).
\]
These are the two estimates of the
[opposite-pair argument](COUPLED-SYMMETRIC-RETURN.md#5-producing-opposite-pairs-of-blocks).
Thus either the word is eventually periodic, or the doubling
continues to the largest dyadic level under the fixed cutoff.
As in §7 of the zero-overlap proof, the scalar weak word
estimate there gives a physical logarithmic word rate at most
$(1+\xi)(1-l_1)$ for any prescribed small $\xi>0$.
Only the scalar estimates and the signs of $x$ are needed,
so varying the normalization along the sequence is allowed.
The three hidden constraints at the common rate from (6)
and (4) imply nullity exactly as in §5.

## 7. Combining the ranges

For $c\ge c_0$ use the
[positive-overlap proof](TWO-BOUNDED-OVERLAP.md) at that fixed
lower bound. Its uniform estimates apply under an activation
cap. In detail, (1) and the joint geometric estimates already
hold. The angular proof bounds both readouts from below
relative to $r$ by compactness of the bounded Gram family with
off-diagonal entry at least $c_0$. The same family bounds the
two spectral gaps there. On the tail, all Taylor errors are
in the displacements with rectified limits bounded. For the
volume proof the analytic neighborhoods are local and need
not have uniform radii over the possible hidden limits. The
uniform hidden-slice constant uses just the gradients and the
Gram bound. One may therefore localize to bounded balls for
volume without changing the small-step choices.

Take the minimum of the three step bounds for zero overlap,
$0<c<c_0$ and $c\ge c_0$. For the nullity arguments throughout
use the countable localizations of the zero-overlap and coupled
proofs: fixed masks, finite or countable word-list choices,
rational decay bounds with strict volume slack, local balls
and tube constants, and integer start times. No uncountable
union of separate endpoint null sets occurs. Periodic words
or eventually fixed masks have zero word rate.

All changing rows at lengths four and six have now been
excluded up to null sets. At length five the remaining
possibility has both masks changing. By the finite classification
both readouts are negative and both limiting probe gates
strictly positive. Convergence of the live contribution to
zero from below gives the assertion including zero frozen
offset. We make no claim that this final event has positive
probability or that arbitrary activation caps may be combined
at a common step.

Two independent AI reviews checked the individual scales,
the invariant graph, common multiplier and moving translation.
Run `python -B verify_o8_uniform_pair.py` for 400 exact
ratio and characteristic comparisons and 288 weighted product
and translation tests, including couplings as small as $2^{-120}$.
They test the finite algebra, not the infinite-time mode argument.
