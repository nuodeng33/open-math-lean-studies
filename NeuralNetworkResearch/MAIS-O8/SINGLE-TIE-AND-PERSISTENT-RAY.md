# O8 — a single recurrent tie and the persistent length-four ray

This is a supplementary derivation. The main length-four result uses
[the shorter near-critical proof](LENGTH-FOUR-NEAR-CRITICAL.md), which
has a separate neutral-case volume argument. The further extensions
in this note are research candidates and have not received the same
independent audit.

This note studies a convergent, infinitely reversing trajectory on a
one-live tail. The starting point is
[alternation and exclusion of fast limits](ALTERNATION-AND-NULL-FAST-LIMITS.md).
All additional small-step restrictions below are for fixed data. They
can be imposed simultaneously for finitely many masks. They do not
depend on the initial state or on the limiting curvature.

## Scope

* With one recurrent training gate and two independent limiting
  gradients, if both gradients move its gate in the same strict
  direction for a fixed readout sign, the mask is eventually periodic
  of period at most two. This includes the neutral scalar resonance
  of either smooth mask.
* For opposite strict directions we give exclusions under the
  geometric hypotheses in Section 4, including the length-four ray
  \((33,-3,-11)\) when its only tie is recurrent.
* At the persistent ray \((16,-1,-4)\) in length four, at most one
  gate requires the single-tie analysis. We give the precise remaining
  exceptional cases in Section 5. The conclusion is almost-sure
  exclusion whenever the mask becomes periodic as above.

The results do not settle all possible multiple ties, zero directional
derivatives, or the full positive-diversity selection limit.

## 1. Local equations

Use the input vectors \(x_i=(1,p_i,c_i)\), labels
\(y_i=\operatorname{sign}(c_i-p_i)\) and weights
\(\omega_i=(1-\varepsilon)\mathbf 1_{\{c_i=L\}}/L+\varepsilon/L^2\)
of [the endpoint argument](REVERSAL-ENDPOINTS.md). Suppose \(L\ge4\),
\(0<\varepsilon\le1\). Write
\[
 H(u)=\tfrac12\sum_i\omega_i y_i[u\cdot x_i]_+,\qquad
 h_M=\tfrac12\sum_{i\in M}\omega_i y_i x_i,\qquad
 w=u-u_* .
\]
Here \(u_*\ne0\) is the hidden limit, \(H(u_*)=0\),
\(a\to0\), and \(\sum a^2<\infty\). We work on the tail of strict
alternation, off finite gate ties and zero readouts. The earlier
results give these hypotheses almost surely on infinite reversal,
together with
\[
 Q=\tfrac\eta4\sum_i\omega_i [u_*\cdot x_i]_+^2,\qquad
 q=Q-1\ge q_*>0,\qquad \kappa=1-q=2-Q>0 .                \tag{1}
\]
Here \(q_*\) depends only on the data, for example \(1/(256L^2)\).
Throughout, a constant in a tail estimate may depend on the limit and
fixed step. A step-size condition imposed before taking the tail
must be uniform in the allowed \(Q\).

The readout and hidden updates on the current mask \(M\) are
\[
 a'=-(Q_k-1)a+\eta H(u),\qquad
 u'=u+\eta a\,g,\qquad
 g=\sum_{i\in M}\frac{\omega_i y_i x_i}{1+e^{y_i a (u\cdot x_i)}} .
\]
The scalar mean-value formula defining \(Q_k\) is given in the
endpoint argument. With
\[
 S_M=\tfrac14\sum_{i\in M}\omega_i x_i x_i^\top,\qquad
 v=S_M u_*
\]
the vector \(v\) is common to all tail masks. Strict gates have
stabilized and other inputs vanish at the limit. Taylor expansion at
zero logit gives
\[
 \begin{split}
 H(u)&=h_M\cdot w,\qquad h_M\cdot u_*=0,\\
 g&=h_M-a v-aS_M w+O(|a|^3),\\
 Q_k&=Q+2\eta v\cdot w+\eta w^\top S_Mw+O(a^2).
 \end{split}                                           \tag{2}
\]
Indeed the sigmoid has zero second derivative at zero. Taking the
inner product of the hidden step with \(u_*\) and summing to the
limit yields
\[
 u_*\cdot w_k=(Q+o(1))T_k,\qquad T_k=\sum_{j\ge k}a_j^2 . \tag{3}
\]
The errors in (2) are uniform on a fixed late bounded neighborhood,
across the finitely many masks.

### Ratios of successive amplitudes

Set \(A_i=|a_i|\), \(r_i=A_{i+1}/A_i\),
\(\delta_i=\eta(H(u_{i+1})-H(u_i))/a_i\). On a late tail
\[
 r_i(\kappa+o(1)+r_{i+1})=q+\delta_i+o(1),\qquad
 |\delta_i|\le C\eta^2.                                 \tag{4}
\]
Here \(C\) is a data constant by the Lipschitz bound on \(H\).
All ratios and reciprocals are bounded for a fixed trajectory
since \(q\ge q_*\), \(\kappa>0\), and the step is sufficiently small.
For each fixed \(b>0\), if \(\kappa\ge b\), then
\(r_i=q+O_b(\eta^2)+o(1)\), with uniform data constants. Indeed if
\(m,M\) are the lower and upper limits of \(r_i\), then
\(M(\kappa+m)\le q+C\eta^2\) and
\(m(\kappa+M)\ge q-C\eta^2\). Subtraction gives the spread bound
and comparison with \(q(\kappa+q)=q\) gives the claim.

Pair a positive step of amplitude \(P\) with the next negative
step of amplitude \(N\). Use subscript \(+\) for the next pair,
and the word middle for the state of amplitude \(N\). Write
\[
 d=P-N,\qquad r=N/P,\qquad
 d=(2-Q_k)P+\eta H(u_k).
\]
The last equality uses the positive starting state \(k\). At two
successive steps \(p,n\) in a pair, (4) gives
\[
 \begin{split}
 P_+/P&=q+\delta_p-\kappa r+o(1),\\
 r_+ -r&=
 \frac{r(\delta_n-\delta_p)
   -\kappa(q+\delta_p-\kappa r-r^2)+o(1)}
      {P_+/P}.
 \end{split}                                           \tag{5}
\]
In particular, with \(\kappa\) and \(\eta\) sufficiently small and
\(r\le1\), the denominator stays bounded below, and
\(r_+\le r+O(\kappa+\eta^2)+o(1)\).
For a step staying in one chamber
\(\delta_i=\eta^2\|h_M\|^2+o(1)\).

### Finite runs in one smooth mask

Let \(k_M=\|h_M\|^2\) and
\(\lambda_M=\eta^2 k_M-2\kappa\).
On any run of consecutive steps of a common mask \(M\) with
\(\lambda_M\ne0\), there is a constant \(C_M\), uniform over
all sufficiently late such runs on this trajectory, with
\[
 \sum_{j=l}^{t} A_j^2\le C_M(A_l^2+A_t^2).              \tag{6}
\]
The masks in (6) are required at the states \(l,\ldots,t\).
For steps ending before or at \(t\), the vector
\(X=(a,H(u))\) evolves by the matrix
\(\left(\begin{smallmatrix}-q&\eta\\ \eta k_M&1\end{smallmatrix}\right)\)
plus \(o(\|X\|)\), by (2). This matrix has eigenvalues one strictly
above 1 and one negative, the latter equal to \(-1\) precisely when
\(\lambda_M=0\). Diagonalize it over the reals. For a coordinate
updated as \(y'=b y+e\) with \(|b|<1\), the squared norm summed on
the run is bounded by a constant times the initial square plus the
sum of the squared errors. This follows by the triangle inequality
for the Euclidean norm of the finite sequence of translates in the
geometric series. If \(|b|>1\), iterate backward from the terminal
square instead. Sum these inequalities and absorb the \(o(\|X\|)\)
errors on a late tail. Equation (4) and the scalar step give
\(\|X_j\|\le C A_j\), which proves (6).

### Why period one or two suffices

A fixed nonempty mask at a convergent endpoint has a null basin by
[the finite endpoint theorem](ZERO-DIVERSITY-FINITE-DECISION.md).
The same conclusion holds for two alternating masks with linearly
independent \(h_0,h_1\). Each mask extension fixes \((0,u_*)\)
and has derivative
\[
 J_i=\begin{pmatrix}-q&\eta h_i^\top\\ \eta h_i&I\end{pmatrix}.
\]
On the three-dimensional subspace spanned by the readout axis and
the two gradients, direct expansion gives
\[
 \det(J_1J_0-I)=\eta^4(k_0 k_1-(h_0\cdot h_1)^2)>0 .
\]
Thus the product has a real eigenvalue above 1, since the determinant
of the product minus \(tI\) becomes negative for large positive
\(t\) on this subspace.

For clarity the product need not be symmetric. Choose a gap between
the top eigenvalue modulus and the remaining smaller moduli, with
a splitting threshold \(\gamma>1\). Use a real invariant splitting
into the top generalized eigenspaces and the complementary space.
Rescaling the Jordan chains gives norms for which the inverse on
the top space has norm less than \(1/\gamma\) and the restriction
on the complement has norm less than \(\gamma\). On a sufficiently
small convex ball, differences whose top norm dominates the
complement norm preserve that cone and expand in the top norm by a
factor above one. This follows by integrating the derivative of the
smooth two-step extension along the joining segment. Points trapped
in the ball forever therefore meet each fiber parallel to the top
space at most once. Fubini, countably many balls and tail start
times, and finite-time absolute continuity prove nullity. The same
argument applies to either phase of the period.

## 2. One recurring gate with slopes of the same sign

Suppose precisely one gate recurs. Include any permanently active
ties in both masks. If necessary negate all labels together with
the readout, a conjugacy leaving the hidden update unchanged, so
the tied label is positive. Write \(x\) for its normal, \(z=x\cdot w\)
and \(h_0,h_1\) for the inactive and active gradients. Thus
\[
 h_1=h_0+\tau x,\quad \tau>0,\qquad
 H=h_0\cdot w+\tau[z]_+,\qquad
 c_i=x\cdot h_i,\quad k_i=\|h_i\|^2 .
\]
Throughout the single-gate analysis suppose \(h_0,h_1\) independent.
Set \(b=\|h_0-c_0 x/\|x\|^2\|^2>0\).
If \(c_0,c_1\) are both negative, replace \(x\) by \(-x\) and
swap the mask indices, using \([z]_+=z+[-z]_+\). In these coordinates
the mask marked 0 can be the originally active one. Formulas (2)
continue to use the actual mask. It is enough to consider
\(0<c_0<c_1\).

**Theorem 1.** For sufficiently small fixed steps, in this case
the mask is eventually constant or alternating.

A positive step increases \(z\), and the following negative step
decreases it. The possible status pairs are \(00,01,11\). We first
show that a tail with recurrence can have only \(00,01\).
Fix numbers \(c_0/c_1<r_0<r_1<1\).
If \(\kappa\) exceeds a fixed small positive constant, (4) makes
\(r\) uniformly less than one on a late tail for sufficiently small
\(\eta\). In state \(11\) the pair displacement in \(z\) is
\(\eta c_1(P-N)+O(P^2)\), so this state persists forever.

For \(\kappa\) below that constant, entry into a positive-start
active state from an inactive one requires pair \(01\) and
\(r\le c_0/c_1+o(1)\), by the two gate steps. Formula (5) then
gives \(r_+\le r_0\) by first choosing the cutoff on \(\kappa\)
and then \(\eta\) small. A pair \(11\) with \(r\le r_1\)
ends at another active start. Both steps keep the same mask,
so \(\delta_n-\delta_p=o(1)\). In (5) the quantity
\(q+\delta_p-\kappa r-r^2\) stays strictly positive. Since
\(\kappa>0\) is fixed on the trajectory, the bound \(r\le r_1\)
persists. This proves the assertion about the late pairs.

It suffices to exclude infinitely many pairs of both types \(00\)
and \(01\). Put
\[
 l=h_0-(k_0/c_0)x,\quad L_k=l\cdot w_k,\quad \Lambda=l\cdot v .
\]
Then \(l\cdot h_0=0\), \(l\cdot x<0\), and on the late pairs
\[
 L_+-L=-\eta\tau(l\cdot x)N\,\mathbf1_{01}
        -\eta(\Lambda+o(1))(P^2+N^2).                   \tag{7}
\]
A last \(00\) pair before \(01\) must have, at its middle step,
\[
 L_{\rm mid}\ \ge\ H_{\rm mid}
 \ \ge\ \frac{\kappa}{2\eta}N                         \tag{8}
\]
on a late tail. Indeed the negative step then the positive step
carry \(z\) from negative to positive using gradient \(h_0\) twice.
They require \(P_+\ge N-O(N^2)\), which gives (8) by the scalar step.

If \(\Lambda<0\), each individual step increases \(L\) on a late
tail, by (2) and the nonnegative leading jump at an active negative
step. Thus \(L\le0\), contradicting (8). If \(\lambda_0\ne0\),
sum (7) from the start of a last \(00\) before \(01\) through
arbitrarily many subsequent \(01\) pairs, stopping just after a
pair \(01\). The total quadratic cost is at most a constant times
the sum of \(N^2\) over those \(01\) pairs. Indeed (6) applies
to each intervening run of \(00\), and all endpoint amplitudes
are bounded by a constant times the adjacent \(01\) amplitudes
by (4). The initial \(00\) costs at most the same bound from the
first \(01\). On a late tail the strictly positive linear terms
dominate. Passing to the limit gives \(L\le0\) at the initial
positive state and \(L_{\rm mid}\le O(P^2)\), contradicting (8).
The remaining case \(\lambda_0=0,\ \Lambda\ge0\) is proved next.

## 3. The neutral smooth mask in Theorem 1

Assume \(\eta^2 k_0=2\kappa\), \(\Lambda\ge0\), with only
\(00,01\) pairs and both occurring infinitely often.

### 3.1. A one-sided ratio bound

At each positive start \(z<0\), and
\(0\le[z_{\rm mid}]_+\le\eta c_0 P+O(P^2)\).
Using (2) in the two scalar steps and then the change of
\(H=h_0\cdot w\) between positive starts gives
\[
 \begin{split}
 P_+&=P+\kappa d+\eta\tau[z_{\rm mid}]_++o(P),\\
 d_+&=(1+\kappa^2+\eta^2 k_0)d
 +\kappa\eta\tau[z_{\rm mid}]_+
 -\eta^2\tau c_0 N\,\mathbf1_{01}+o(P).
 \end{split}                                           \tag{9}
\]
If \(d/P=-t\le-\delta<0\), subtract \((d/P)P_+\) from
\(d_+\) and divide by \(P\). The result is bounded above by
\[
 -t(\kappa^2+\eta^2 k_0+\kappa t)
 -\eta^2\tau c_0(1-\kappa)\mathbf1_{01}+o(1).
\]
The uniform upper bound on \(P_+/P\) now forces \(d/P\) to decrease
by a fixed amount at every subsequent pair if it ever falls below
\(-\delta\) sufficiently late. This contradicts (4). Hence
\[
 d/P\ge-o(1),\qquad P_+/P\ge1-o(1),\qquad T_k/P^2\to\infty .
                                                               \tag{10}
\]
For the last statement compare with any fixed number of subsequent
positive starts, then let their number grow.

### 3.2. Amplitude about the eigenvalue \(-1\)

Define at either sign
\[
 C_k=\operatorname{sign}(a_k)(a_k-\eta h_0\cdot w_k/2).
\]
At a positive start \(C_k=(1+(2-Q_k)/2)P-d/2\ge P/2\)
eventually. The amplitude tends to zero. Expanding the exact step
and using \(\eta^2 k_0=2\kappa\) gives
\[
 \begin{split}
 C_{k+1}-C_k={}&(Q_k-Q)A_k
 -s_k\eta\tau[z_k]_+
 +\tfrac12\eta^2\tau c_0 A_k\mathbf1_{\{z_k>0\}}\\
 &-\tfrac12 s_k\eta^2 A_k^2 h_0\cdot v
 +O(A_k^2\|S_{M_k}w_k\|+A_k^4),
 \qquad s_k=\operatorname{sign}(a_k).
 \end{split}                                           \tag{11}
\]
Both hinge contributions are nonnegative since only negative
steps can be active. A pair \(01\) therefore increases \(C\)
by at least \(cP\) for some \(c>0\) on a late tail, using (4).

For a \(00\) pair put \(S=S_0\) for its actual pre-step matrix and
\[
 R=T_k+w_k^\top S w_k+\Lambda|L_k|,\qquad k
 \text{ the positive start}.
\]
The positive constants \(c,C'\) in the following bounds may
change from line to line. Each is uniform on a late tail of the
fixed trajectory.
\[
 \begin{split}
 |Q_j-Q|&\le C'(P+R)\quad (j=k,k+1),\\
 |d_+-(1+\kappa^2+\eta^2 k_0)d|
     &\le C'P(P+R),\\
 C_{k+2}-C_k&\ge cPR-C'(P|d|+P^3).                     \tag{12}
 \end{split}
\]
We give details because the scalar linearization alone has a
neutral direction.

The vectors \(h_0,l,u_*\) are a nonzero orthogonal basis.
Writing \(a_H=(v\cdot h_0)/k_0\),
\(a_L=\Lambda/\|l\|^2\), \(a_T=(v\cdot u_*)/\|u_*\|^2>0\),
\[
 v\cdot w_j=a_H H_j+a_L L_j+a_T u_*\cdot w_j
 \quad (j=k,k+1).
\]
Here \(H_j=H(u_j)\). We have \(H_j=O(P)\) by the scalar step
and (4). Also \(L_{k+1}=L_k+O(P^2)\),
\(u_*\cdot w_j=(Q+o(1))T_j\), and
\(w_{k+1}^\top S w_{k+1}\le2w_k^\top S w_k+O(P^2)\).
These prove the first bound in (12).
At the next positive start \(k+2\) the mask is still 0, and the
same estimates hold there. In particular
\[
 P_+-P=\kappa d+O(P(P+R)).
\]
This follows by the same expansion as (9), since the gradient
error in (2) is \(O(P)\) and the scalar coefficient errors are
\(O(P+R)\). Using the change of \(H\) across the pair now proves
the second bound in (12).

For the last bound, first
\[
 L_{k+1}\ge H_{k+1}
   =(P_+-(Q_{k+1}-1)N)/\eta
   \ge \kappa P/\eta-C'(|d|+P(P+R)).
\]
Thus either \(L_j\ge0\) or its negative part is at most
\(C'(|d|+P(P+R))\) at both states. The term with coefficient
\(a_L\ge0\) in the weighted sum
\(\sum_{j=k}^{k+1} A_j v\cdot w_j\)
is bounded below by
\(cP\Lambda|L_k|-C'(P|d|+P^2(P+R))\), with the first term zero
if \(\Lambda=0\). The radial term is bounded below by \(cPT_k\)
using (3) and the first state alone. The remaining signed term
has the cancellation
\[
 \eta(P H_k+N H_{k+1})
 =q(P^2-N^2)+N(P_+-P)+O(P^2(P+R))
 =O(P|d|+P^2(P+R)).
\]
The correction in (11) involving \(h_0\cdot v\) is
\(O(P|d|)\) after summing. By (2) the quadratic terms
\(\eta A_j w_j^\top S w_j\) are nonnegative and give at least
\(\eta P w_k^\top S w_k\). They absorb the errors involving
\(A_j^2\|S w_j\|\) at cost \(O(P^3)\) by Young's inequality and
\(\|S w_j\|\le\sqrt{\|S\|}\sqrt{w_j^\top S w_j}\).
All \(O(P^2R)\) terms are absorbed into the positive \(PR\) term
on a late tail. This proves (12).

### 3.3. Summation

On \(00\), (10) and the second line of (12) give
\[
 |d|P\le \gamma |d_+|P_+ + C'P^2(P+R)
\]
for a fixed \((1+\kappa^2+\eta^2 k_0)^{-1}<\gamma<1\)
and sufficiently late times. On \(01\) simply use
\(|d|P\le C'P^2\). Summing over any finite consecutive list of
pairs starting sufficiently late gives
\[
 \sum_{00} |d|P
 \le C'\left[\sum_{01}P^2+\sum_{00}P^2(P+R)+P_{\rm end}^2\right],
\]
where \(P_{\rm end}\) starts the next pair. By (10), \(P^3=o(PR)\)
on \(00\). Consequently the sum in (11) over the list is bounded
below by
\[
 c'\left[\sum_{01}P+\sum_{00} PR\right]-C'P_{\rm end}^2
\]
for some \(c'>0\), after increasing the tail start. Let the endpoint
go to infinity. The left side tends to the negative of a strictly
positive starting amplitude. This contradicts the displayed bound
and completes Theorem 1.

## 4. Opposite gate slopes

Use the same single-tie notation with \(c_0<0<c_1\), and suppose
\(h_0\cdot h_1\ge0\). Both gradient norms are positive. Let
\(k_L=\min(k_0,k_1)\), \(k_U=\max(k_0,k_1)\), and use the
corresponding subscripts for \(\lambda_i=\eta^2 k_i-2\kappa\).
In this section \(L,U\) as subscripts denote the smaller and larger
squared norms. For \(i=0,1\) put
\[
 l_i=h_i-(k_i/c_i)x,\qquad \Lambda_i=l_i\cdot v .
\]

**Theorem 2.** Each of the following conditions excludes recurrence
of the tie.

1. \(\lambda_L>0\), or \(\lambda_L<0\) and \(\lambda_U\le0\).
2. \(\lambda_L<0<\lambda_U\).
3. \(\lambda_L=0<\lambda_U\) and \(\Lambda_L>0\).

The case of equal squared norms with both \(\lambda_i=0\), and
the remaining neutral case with \(\Lambda_L\le0\), are left open
by this theorem.

A positive step moves \(z\) away from zero. Hence the two pre-step
masks of each pair coincide, say with index \(i\). A change can
only occur on the second step. The local expansions give
\[
 \begin{split}
 w_+-w&=\eta d h_i-\eta(P^2+N^2)(v+o(1)),\\
 P_+&=(1+\lambda_i)P+\kappa d+o(P),\\
 d_+&=(1+\kappa^2+\eta^2 b_i)d+\kappa\lambda_i P+o(P),
 \end{split}                                           \tag{13}
\]
where \(b_i\) lies between \(k_i\) and \(h_0\cdot h_1\).
For the last formula integrate the piecewise-linear function
\(H\) along the straight segment between the two positive starts.
Its slope is a convex combination of the two gradients, with inner
product \(b_i\) against \(h_i\). Thus \(b_i\ge0\), including on a
crossing. A crossing requires \(d\le C'P^2\) by the first line.
On any complete run of mask \(i\) starting and ending at successive
mask changes, with the final step included, summing \(z/c_i\)
gives
\[
 \sum_{\rm run} d\le C'\sum_{\rm run}P^2 .              \tag{14}
\]
Here the gate divided by \(c_i\) starts positive and ends negative.

If \(\lambda_L>0\), (2) and the identity
\[
 \Delta(\|w\|^2+a^2)=(a+a')^2+(\lambda_i+o(1))a^2
\]
contradict convergence. When \(\lambda_L<0\) and
\(\lambda_U\le0\), a late crossing out of mask \(L\) makes
\(d_+/P_+\le-\delta<0\) for a fixed sufficiently small \(\delta\)
by (13). This cone persists. Indeed for \(d/P=-t\le-\delta\),
\[
 (d_+ +tP_+)/P
 =-t(\kappa^2+\eta^2 b_i+\kappa t)+(\kappa+t)\lambda_i+o(1)
\]
is uniformly strictly negative. Thus the ratio decreases by a fixed
amount forever, contrary to (4).

For the remaining arguments assume \(\lambda_U>0\) and
\(\lambda_L\le0\). This forces \(\kappa=O(\eta^2)\). In a mask
with \(\lambda_i\ge0\), a positive ratio \(d/P\ge\delta>0\)
at a sufficiently late time precludes further changes. The gate
moves away from zero and, for \(t=d/P\in[\delta,1]\), the smooth
version of (13) gives
\[
 (d_+-tP_+)/P=\kappa[\lambda_i+(2+\kappa)t-t^2]+o(1)>0.
\]
The threshold \(\delta\) here can depend on the fixed step and
limit. In mask \(U\) any \(d\ge0\) gives \(d_+/P_+\ge\delta>0\)
by (13), so on a recurrent trajectory it must be the last pair in
its run, with \(d=O(P^2)\).

Suppose first that \(\lambda_L<0<\lambda_U\).
At the beginning of every sufficiently late \(U\) run,
\(d/P\le-\delta\) because of the preceding \(L\) crossing.
At its last pair either \(d/P\le-\delta'\) or its preceding
pair in the same run satisfies \(d_{\rm prev}/P_{\rm prev}
\le-\delta''\). Indeed choose \(\delta'>0\) smaller than the entry
bound and much smaller than \(\kappa\lambda_U\) divided by an
upper bound for \(P_+/P\). Solve the last line of (13) for the
preceding \(d\). All other \(d\)'s in this run are negative,
except possibly the last with positive part \(O(P^2)\).
By (4), adjacent pair magnitudes are comparable. It follows that
\[
 \sum_U d\le -c'(P_{\rm first}+P_{\rm last})+
             C'P_{\rm last}^2                         \tag{15}
\]
for each such run. The constants can be decreased to account for
the same negative term paying both endpoints.

Let \(h_\perp=h_i-c_i x/\|x\|^2\), common to both masks, and
\(Y=h_\perp\cdot w\). Then
\(\Delta_{\rm pair}Y=\eta b d+O(P^2)\).
Sum from the beginning of any late \(U\) run through the end of
a later \(U\) run. Estimate the intervening \(L\) runs by (14).
By (6), all quadratic errors over these runs are bounded by a
constant times the sum of squared \(U\)-endpoint magnitudes, since
the adjacent endpoints are comparable. Thus (15) gives a negative
total change bounded above by \(-c''P_{\rm first}\) on a late
tail. Passing to the limit shows \(Y>0\) at every such starting
state. But at that state
\[
 H=Y+c_i z/\|x\|^2\ge Y,\qquad d=(2-Q_k)P+\eta H>0,
\]
contrary to its negative entry ratio.

Finally let \(\lambda_L=0<\lambda_U\) and \(\Lambda_L>0\).
In \(U\), any \(d\ge0\) would force a strictly positive ratio
at the next state, permanent in either mask by the preceding cone
argument. Hence \(d<0\) there. For \(Z=l_L\cdot w\) the first
line of (13) gives
\[
 Z_+-Z=\eta b(1-c_i/c_L)d
       -\eta(P^2+N^2)(\Lambda_L+o(1)).
\]
It is strictly negative in either mask on the tail. Thus \(Z>0\).
In mask \(L\), \(H=Z+k_L z/c_L\ge Z\), making
\(d\ge(\kappa/2)P\) eventually. This forbids a crossing and
completes the proof.

### The length-four ray \((33,-3,-11)\)

At this ray the single tie is \(x=(1,0,3)\). In common units
\(\varepsilon/32\), the two gradients are
\(h_0=(-1,-11,0)\), \(h_1=(0,-11,3)\). Thus the slopes are
\(-1,9\), their dot product is \(121\) and \(k_0<k_1\).
Here \(l_0\) has coordinates \((121,-11,366)\) in the same units.
Its dot product with every input is strictly positive, hence
\(\Lambda_0>0\). Theorem 2 excludes recurrence at this endpoint
for every allowed curvature.

## 5. The persistent double tie at length four

**Theorem 3.** At a positive multiple of \(u^\circ=(16,-1,-4)\)
the mask of the positive-label tie is eventually constant on each
of the two readout phases. The endpoint has null basin among the
infinitely reversing trajectories except possibly in the following
cases. Put \(\alpha=(4-3\varepsilon)/\varepsilon\ge1\).

* The positive-label tie is permanently on, the negative-label
  tie is recurrent, and \(\alpha=2\) or \(4\).
* The same statuses hold, \(3\le\alpha<4\), and the smaller
  squared gradient norm satisfies
  \(2\kappa=\eta^2\min(k_0,k_1)\). Here the norms are those of the
  two actual gradients with the positive tie on.

This is an exclusion result. The list gives no existence assertion
for an exceptional trajectory or for a positive-measure basin.

Write \(X=(1,0,4)\), \(Y=(1,4,3)\) for the two tied inputs of
labels positive and negative. In common units \(s_0=\varepsilon/32\),
the possible gradients are
\[
 h/s_0=h^\circ+\alpha E X-A Y,\qquad h^\circ=(1,-12,7).
\]
Indeed the strict active points have \(c=1,2,3\), \(p\ne c\)
and \(16-p-4c>0\). Summing their signed features gives
\(h^\circ\). Here \(E,A\) denote activation of \(X,Y\).
Their directional derivatives in these units are
\[
 X\cdot h/s_0=29+17\alpha E-13 A,\qquad
 Y\cdot h/s_0=-26+13\alpha E-26 A.                       \tag{16}
\]
Every possible squared norm is at least \(194s_0^2\), by direct
expansion. Thus the energy identity in Section 4 requires
\[
 \kappa\ge97\eta^2 s_0^2.                               \tag{17}
\]
A strict violation would make the energy eventually strictly
increasing to zero from nonnegative values.

### 5.1. Stabilization of \(X\) at the positive starts

Here the readout uses its original sign. The \(X\) gate always
increases on a positive step and decreases on a negative one.
An off-to-on transition between positive starts requires \(X\)
active in the middle. If \(A,B\) are the \(Y\) statuses at the
first and middle states, \(B\le A\) because the initial \(X\)
is off. By (16) the transition requires
\[
 r\le\frac{29-13A}{29+17\alpha-13B}+o(1)
       \le\frac{29}{29+17\alpha}+o(1).                  \tag{18}
\]
Set \(r_0=30/(29+17\alpha)\). At any positive start with \(X\)
on, \(r\le r_0\) suffices to keep \(X\) on at the next start.
Indeed the smallest initial \(X\)-direction is \(16+17\alpha\),
exceeding \(30\), while the largest middle one is \(29+17\alpha\).

If \(\kappa\) is bounded below by a fixed small cutoff, (4) gives
\(r=q+O(\eta^2)+o(1)\) uniformly, with constants depending on
that cutoff. If transitions (18) recur, this places all sufficiently
late ratios below \(r_0\) after making the step sufficiently small,
a contradiction.

Choose the cutoff in \(\kappa\) at most \(1/100\), and small enough
that (5), (18) give \(r_+\le r_0\) at late off-to-on transitions
for sufficiently small \(\eta\). To prove invariance thereafter,
consider an on start with \(r\le r_0\). All three consecutive
\(X\) statuses are on. Put \(h_b=h^\circ+\alpha X\).
Up to errors \(o(1)\), both \(\delta_p,\delta_n\) belong to
\(\eta^2s_0^2\) times the interval spanned by the pairwise inner
products of \(h_b,h_b-Y\). This follows by integrating \(H\) along
each hidden step. The interval width is at most
\(2|13\alpha-26|+26\), and its minimum is positive. In particular
\[
 r_0(2|13\alpha-26|+26)\le46 .
\]
For \(1\le\alpha\le3\) use \(2|13\alpha-26|+26\le52\).
For \(\alpha\ge3\) use \(2|13\alpha-26|+26\le26\alpha\).
Also \(q-\kappa r-r^2>0.55\), by
\(r\le30/46\) and \(\kappa\le1/100\).
Thus the numerator for \(r_+-r\) in (5) is at most
\[
 46\eta^2 s_0^2-0.55\kappa+o(1)<0
\]
eventually by (17). This proves invariance. In all cases \(X\)
at the positive starts eventually stabilizes.

### 5.2. When \(X\) is off at the positive starts

Set \(Z_X=X\cdot w\), \(Z_Y=Y\cdot w\), and define
\[
 l=h^\circ-(194/29)X,\qquad
 D=-l\cdot Y/52,\qquad
 F(w)=l\cdot w+D[Z_Y]_+ .
\]
Here \(D=63/29\). Both \(l=(-165,-348,-573)/29\) and
\(l+D Y=(-102,-96,-384)/29\)
have strictly negative coordinates. At a state with \(Y\) status
\(A\), \(l_A=l+D A Y\) satisfies
\[
 l_A\cdot(h^\circ-A Y)=0 .
\]
Indeed \(Y\cdot(h^\circ-Y)=-52\). By convexity, the change in
\(F\) is at least \(l_A\cdot\Delta w\). At positive steps \(X\)
is off and the linear term vanishes. At negative steps, any active
\(X\) contributes a strictly positive leading term because
\(l_A\cdot X<0\). The quadratic term on either step is
\(-\eta a^2(l_A\cdot v+o(1))>0\), since \(v\) is a nonzero
nonnegative combination of strict active inputs. Thus \(F\)
strictly increases on this tail and tends to zero.

Whenever \(X\) is off at a negative middle state, we have
\[
 H/s_0=l\cdot w+(194/29)Z_X-[Z_Y]_+\le F(w)<0 .
\]
Consequently \(P_+<(1-\kappa/2)N\) eventually. The negative step
can only activate \(Y\) when \(X\) is off. Its \(X\)-direction is
therefore at least the one at the next positive start, by (16).
The two steps together decrease \(Z_X\) strictly, since their
linear decrease is at least a fixed positive multiple of \(N\)
and their errors are \(O(N^2)\). This proves that \(X\) remains
off at all later negative states too. If it is eventually always
off, the only possible recurring gate is \(Y\), with slopes of
the same strict sign, and Theorem 1 applies.

It remains to consider \(X\) always off at the positive starts and
always on in the middle. We show that both phase statuses of \(Y\)
stabilize. If \(\kappa\) is above the fixed cutoff, (4) gives
\(r\le1.01\) eventually for sufficiently small steps. If \(\kappa\)
is below the cutoff, \(P_+/P\le1.01\) by (5), after making the step
sufficiently small and going to a late tail. In the latter case,
\(Z_X\) at the next middle state is positive while it was negative
at the current start. Adding the three intervening steps gives
\[
 r\le\frac{29-13A+1.01(29-13A_+)}
            {29+17\alpha-13B}+o(1).                    \tag{19}
\]
The \(Y\) gate decreases on the initial positive step, so \(B\le A\).
The pair change in \(Z_Y\) divided by \(\eta s_0 P\) is
\[
 -26(1+A)+(26+26B-13\alpha)r+o(1).                      \tag{20}
\]
It is strictly negative if \(r\le1.01\). For (19), when \(B=0\)
one has \(r\le 2.01\cdot29/46+o(1)<1.28\), and the positive
coefficient in (20) is at most 13. When \(B=1\), also \(A=1\).
If \(26+26B-13\alpha\le0\), (20) is immediate. Otherwise the
negative step increases \(Z_Y\), so \(A_+=1\) and (19) gives
\(r\le2.01\cdot16/33+o(1)<1\). Thus \(Z_Y\) strictly decreases
at the positive starts in all cases. As its limit is zero, it
must be positive there, so \(A=1\) eventually.

Between successive middle states, the change of \(Z_Y\) divided
by \(\eta s_0 N\) is now
\[
 26+26B-13\alpha-52P_+/N+o(1).
\]
Below the small cutoff on \(\kappa\), (19) gives \(r<1.28\)
whenever \(B=0\), and (5) gives \(P_+/N>1/2\) there. Hence \(B=0\)
persists. Above the cutoff \(P_+/N=q+O(\eta^2)+o(1)\) by (4).
If \(q\ge(39-13\alpha)/52\), the change at \(B=0\) is strictly
negative for sufficiently small steps. Otherwise the change at
\(B=1\) is strictly positive. In either case the middle status
stabilizes. The final period-two gradients are independent because
the first has first coordinate zero in (16)'s units, while the
second has positive first coordinate. Section 1 gives nullity.

### 5.3. When \(X\) is on at the positive starts

The gate stays on at the middle too. If \(Y\) recurs, orient its
label positively by simultaneously negating labels and readout.
In units \(s_0\), the two gradients are \(-h_b,-h_b+Y\),
where \(h_b=h^\circ+\alpha X\). Their slopes along \(Y\) are
\(26-13\alpha,\ 52-13\alpha\), and the gradients are independent.
For \(\alpha<2\) or \(\alpha>4\) use Theorem 1. For
\(2<\alpha<4\) their dot product is positive, and the difference
of squared norms, second minus first in these units, is
\(26(3-\alpha)\). If \(2<\alpha<3\), the smaller-norm index is 0
and
\[
 l_0/s_0=-h_b+
 \frac{194+58\alpha+17\alpha^2}{13\alpha-26}\,Y
\]
has strictly positive coordinates. Thus \(\Lambda_0>0\) and
Theorem 2 applies for every curvature. For \(3\le\alpha<4\)
apply Theorem 2 outside its remaining equality case. At
\(\alpha=2,4\) one slope vanishes, so the two strict-slope
theorems alone do not decide recurrence. This proves Theorem 3.

## 6. Remaining scope

The arguments concern trajectories converging to a particular
type of endpoint. They do not estimate the mass of the exceptional
cases in Theorem 3, handle all other balanced intersections, or
show that both phases of a surviving alternating sign give the
same probability. They do not address simultaneous interaction
of multiple live units. In particular these results by themselves
do not establish existence of the unrestricted fixed-step
positive-diversity limit.
