# O8 — a larger range for exclusion at unequal activation scales

Use the notation of [the secant proof](SECANT-EXPANSION.md),
positive diversity, width two, $L\ge4$ and **any** fixed
step $\eta>0$. Let $l$ be one row, $j=3-l$,
$P=Z_l$ its maximum rectified training height, and put
\[
                      Y=|a_l|+|a_j|+Z_j .
\]

**Theorem.** Let $D(P)\ge1$ be nondecreasing with
$D(2P)=O(D(P))$ as $P\to\infty$. Almost surely there
is no trajectory with infinitely many sign changes of
$a_l$ and
\[
     P\longrightarrow\infty,\qquad
     |a_j|Z_j\le\log D(P),\qquad
                      Y=o\big(P/D(P)^{3/2}\big)               \tag{1}
\]
on a tail, provided $P/D(P)^{3/2}\to\infty$. In particular
for $Y=O(P^{1-\sigma})$ and $|a_j|Z_j\le C+h\log P$,
the excluded range includes
\[
                     0\le 3h/2<\sigma\le1 .
\]
For $D(P)=C_1P^h$ this includes the little-oh case at
$\sigma=3h/2$ for $h<2/3$. The conclusion is simultaneous
even if the comparison function and constants depend
on the path. The proof needs neither small step nor
a bound on inactive depths.

## 1. A clipped curvature at one endpoint

Write
\[
                  J=\sum_i\frac{H_i z_{li}^2}
                                      {1+|a_l| z_{li}} .
\]
First suppose (1) holds on a trajectory. All statements
in this section are deterministic, with nonzero finite-time
readouts. The maximum changes by at most $B^2\eta|a_l|=o(P)$.
Thus $|g_l|\le (|a_l|+|a_l'|)/\eta=o(P/D(P)^{3/2})$
by monotonicity and doubling. Put $s=\operatorname{sgn}(a_l)$
and $W=\max_{y_i=-s}z_{li}$. We have
\[
                             W\ge c P/D(P) .                  \tag{2}
\]
Otherwise take a sequence with $W=o(P/D(P))$.
Until crossing the height range $[P/2,2P]$ on a future
sign run, the magnitude of this readout is uniformly
$o(P/D(P))$, by (1) and doubling. Use the stopped
[sign-run estimate](SECANT-EXPANSION.md#5-a-sign-run-allowing-new-correct-activations)
with this upper bound as its cap. It only needs the cap
inside that range. Its total displacement bound $O(W+\text{cap})$
precludes leaving the range and shows every preactivation
changes by $o(P/D(P))$ through the next reversal.
At the reversed state the original maximizing input
is wrong, has height at least $P/2$ and has residual
at least $\omega_*/(1+D(2P))$. All now-matching heights
are $o(P/D(P))$. The readout derivative therefore has
magnitude at least $c'P/D(P)$, contradicting its bound
also at the reversed vertex. This proves (2).

We claim
\[
                           J\ge c' W^2/D(P).                  \tag{3}
\]
Take a maximizing wrong input $i$. If its signed
margin $m_i\ge0$, then
$0\le m_i\le\log D(P)-|a_l|W$ and
$H_i\ge\omega_i\exp(-m_i)/4$. This proves (3)
using $e^x\ge1+x$.

If $m_i<0$, the wrong terms in the oriented gradient
have magnitude at least $\omega_* W/2$. By (2) and
the gradient bound, a matching input then satisfies
$\beta z\ge c_1 W$, where $z$ denotes its height on
row $l$. Set $t=|a_l| z$ and $D=D(P)$. We have
\[
              z\ge c_1 W,\qquad m\ge t-\log D,\qquad
                      H/\beta\ge\tfrac12\min(1,e^t/D).
\]
If $e^t\le D$, its term in $J$ is at least
$c_1 W z/(2D)$, proving (3). Otherwise use
$c_1 W\le\beta z\le D e^{-t} z$ to get
$1+t\le e^t\le D z/(c_1 W)$. Thus
$H z^2/(1+t)\ge c_1^2 W^2/(2D)$, again proving (3).

It follows that $J\to\infty$ and $Y^2=o(J)$.
No logarithmic factor was lost on large positive margins.

## 2. A secant criterion without the small gradient condition

For fixed $l$, the event
\[
                        J\to\infty,\qquad Y^2=o(J)           \tag{4}
\]
is null. These two tests involve only the actual row
states, so this will also give the simultaneous assertion
about path-dependent bounds.

Take two states with a common training mask. Use the
notation of §2 of the secant proof, with $d$ the
absolute readout difference on $l$ and with complementary
parameter distance at most $d$. Choose the endpoint
$*$ with **larger $|a_l|$**, resolving equality either way.
Then $d\le2|a_l^*|\le2Y^*$. We have
$\bar Y\le C_2 Y^*$ for the arithmetic mean of
the endpoint quantities, since each readout changes
by at most $d$ and $Z_j$ by at most $Bd$.
For the bilinear midpoint margin gradient $q_i$,
\[
   |(q_i)_l|=\bar z_{li},\qquad
   \|(q_i)_\perp\|\le C_3Y^*,\qquad
   |\Delta m_i|\le d(\bar z_{li}+C_3 Y^*) .
\]
Here and below the subscript $l$ on an eight-vector
means the distinguished readout coordinate. Choose
$C_4>4B+4C_3+1$. On the inputs $z_{li}^*\ge C_4Y^*$
we have $\bar z_{li}\ge z_{li}^*/2$ and
$|\Delta m_i|\le 4|a_l^*|z_{li}^*$, using
$|\bar z_{li}-z_{li}^*|\le Bd/2$. The positive divided
difference $\kappa_i$ of the negative sigmoid satisfies
\[
                 \kappa_i\ge
                     H_i^*/\big(\mathrm e(1+|\Delta m_i|)\big).
\]
Indeed integrate its curvature from the chosen endpoint
over a length $\min(1,|\Delta m_i|)$, using log
Lipschitz continuity and the limiting derivative at zero.
The discarded inputs $z_{li}^*<C_4Y^*$ cost at most
$C_4^2(Y^*)^2$ in $J^*$ since $\sum H_i^*\le1$.
Consequently
\[
 \Lambda=\sum_i\kappa_i\bar z_{li}^2
          \ge\frac{J^*-C_4^2(Y^*)^2}{16\mathrm e},\qquad
 \operatorname{tr}G_{\perp\perp}\le2 C_3^2(Y^*)^2
\]
for $G=\sum_i\kappa_i q_i q_i^\top$ as in that proof.
These estimates do not use a gradient or a curvature
comparison between endpoints.

Restrict both states to $Y^2\le\delta J$ and
$J\ge J_0$, for a sufficiently small fixed data
constant $\delta$ and sufficiently large $J_0$
depending on data and step. Then
$\operatorname{tr}G_{\perp\perp}\le\Lambda/64^2$
and $\eta\Lambda/2$ exceeds
$2^{2L^2+1}(1+2\eta B)$. The secant identity and
[cone calculation (5)–(6)](SECANT-EXPANSION.md#the-full-update-difference)
give expansion of the readout difference by at least
$\eta\Lambda/2$ and preservation of the cone.
The [finite mask word argument](SECANT-EXPANSION.md#3-a-finite-mask-word-and-the-null-event)
therefore proves nullity of remaining in these tests
forever after any finite reset. This proves (4) and
the theorem by (2)–(3).

This comparison is for trajectories staying in the
indicated region on a tail. It gives no bound on the
effect of arbitrary interruptions or on the initial
probability of a single late visit.

## 3. Separate one-sided partner costs

Let $D_+(P),D_-(P)\ge1$ each satisfy the same
monotonicity and doubling condition as above. Define
\[
 X(P)=\max_{s=\pm1}D_s(P)\sqrt{D_{-s}(P)} .
\]
The same null conclusion holds with the hypotheses
\[
  P\to\infty,\quad P/X(P)\to\infty,\quad Y=o(P/X(P)),\qquad
             [s a_j]_+ Z_j\le\log D_s(P)\quad(s=\pm1).
\]
Indeed $|g_l|=o(P/X(P))$ as before. At a vertex
of sign $s$, in the proof of (2) the old maximizing
input has label $s$ if $W=o(P/D_s(P))$. When
$a_l$ next has the opposite sign, this input has
margin at most $\log D_s(2P)$, since only partner
contributions of sign $s$ can help it. The displacement
and derivative bounds therefore give $W\ge cP/D_s(P)$.
In the proof of (3) at the original vertex only
partner contributions of sign $-s$ can improve a
wrong margin or worsen a matching one. Hence
$J\ge c'W^2/D_{-s}(P)\ge c''P^2/X(P)^2$.
Criterion (4) again gives a single null set.

In particular for bounds $C+h_s\log P$ on the
two one-sided outputs the power condition becomes
$\max_s(h_s+h_{-s}/2)<\sigma$. A bounded output
on one side permits exponent $h<\sigma$ on the other.
The proof needs these output bounds only at inputs
active on row $l$.

## 4. Checks

Run `python verify_o8_secant_expansion.py` with mpmath.
The examples compare the two actual simultaneous
updates to the bilinear secant identity in 122-digit
arithmetic. They test the trace, expansion, clipping
and mask-count inequalities for 48 pairs on three
grids, including pairs outside condition (A).
They do not test an infinite-time event or certify
the estimates for arbitrary states.
