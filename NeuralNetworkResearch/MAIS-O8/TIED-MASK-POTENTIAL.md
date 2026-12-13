# O8 — a two-step potential for mixed ties at any length

Use the simultaneous logistic update at width one, fixed
$L\ge4$, $0<\varepsilon\le1$, with $x_i=(1,p_i,c_i)$,
$y_i=\operatorname{sgn}(c_i-p_i)$ and
$\omega_i=\varepsilon/L^2+(1-\varepsilon)\mathbf1_{c_i=L}/L$.
Write $b_i=\omega_i/2$, $B=2L+1$ and
\[
                 H(u)=\sum_i b_i y_i [u\cdot x_i]_+ .
\]
Consider a possible limit $(0,u_*)$ with $u_*\ne0$, $H(u_*)=0$
and a nonempty set $J$ of strictly active inputs. Let $F$ be
the training inputs tied at this limit. Assume **both labels**
occur in $F$. Define
\[
 h_0=\sum_{i\in J} b_i y_i x_i,\qquad
 h_S=h_0+\sum_{i\in S} b_i y_i x_i\qquad(S\subseteq F).
\]
Here the subscript zero denotes the empty set. All these
gradients and all tied inputs belong to the plane $u_*^\perp$.

**Theorem.** Suppose
\[
                    y_i\, x_i\cdot h_S>0
                 \qquad(i\in F,\ S\subseteq F).                \tag{1}
\]
For every sufficiently small fixed positive step, the basin of
infinitely reversing trajectories with these limits is null
under any absolutely continuous initial law. The step bound can
be chosen for all such limits at the fixed data. This applies
also after a finite reset to just one train-live row by
[finite-time absolute continuity](ZERO-DIVERSITY-FINITE-DECISION.md)
and a countable union over the reset times.

The test needs only two masks. All input inner products are
positive. For each positive tie the smallest projection occurs
when exactly the negative ties are on. For each negative tie the
largest occurs when exactly the positive ties are on. In
particular (1) is independent of the number of masks one can
visit. Section 5 gives examples with unbounded numbers of ties.
The result includes the [length-six ray at $6/7$](L6-SIX-SEVENTHS.md).
It leaves other projection patterns and zero slopes open in
general.

## 1. Alternation and stretches with every tied input off

Use [convergence](REVERSAL-ENDPOINTS.md) and
[strict alternation](ALTERNATION-AND-NULL-FAST-LIMITS.md),
discarding their null sets and finite-time gate and readout
zeros. Write $a_k$ for the readout, $A_k=|a_k|$, $S_k$ for
the active ties and
\[
      q=Q_\infty-1,\qquad
      Q_\infty=\frac{\eta}{4}\sum_i\omega_i[u_*\cdot x_i]_+^2,
      \qquad \kappa=1-q .
\]
We have $1/(256L^2)<q<1$. On a tail,
\[
 \begin{split}
 a_{k+1}&=-q_k a_k+\eta H(u_k),\qquad q_k\longrightarrow q,\\
 u_{k+1}&=u_k+\eta a_k h_{S_k}+O(A_k^2),\qquad
                          H(u_k)=h_{S_k}\cdot u_k .
 \end{split}                                                   \tag{2}
\]
The errors here and below are along the fixed convergent tail.
We make step choices independently of the trajectory, and can
then go arbitrarily far out on that tail.

Put $\delta_k=\eta(H(u_{k+1})-H(u_k))/a_k$. By (2),
\[
 A_{k+2}=(q_k+\delta_k)A_k-(1-q_{k+1})A_{k+1},\qquad
 \delta_k=\eta^2\bar h_k\cdot h_{S_k}+o(1),                       \tag{3}
\]
where $\bar h_k$ is an average of the gradients along the
segment. The strict gates preserve their signs on these segments.
Condition (1) gives
\[
 h_R\cdot h_S=h_0\cdot h_S+\sum_{i\in R}b_i y_i x_i\cdot h_S
               \ge h_0\cdot h_S\ge\|h_0\|^2 .
\]
There is a fixed strict gap in the last inequality for nonempty
$S$, by (1) at the empty mask. Thus
$\delta_k\ge c_0-o(1)$ for $c_0=\eta^2\|h_0\|^2$, with a
strict positive gap when $S_k\ne\varnothing$. If both ends
have all ties off then $\delta_k=c_0+o(1)$. The consecutive
ratios $A_{k+1}/A_k$ are bounded above and away from zero on
this tail. Positivity of $A_{k+2}$ first gives the upper bound
in (3), then use it one step later in the identity for
$(q_k+\delta_k)A_k/A_{k+1}$.

As in [the positive-tie argument](POSITIVE-MULTIPLE-TIES.md#2-a-scalar-controlling-runs-with-every-tied-gate-off)
the quantity $W_k=A_{k+1}+(1+\kappa)A_k$ satisfies
\[
             W_{k+1}-W_k=(\delta_k-2\kappa)A_k+o(A_k).
\]
If $c_0>2\kappa$ this contradicts $W_k\to0$. At equality
the nonempty $S_k$ have zero upper density. Indeed
$\log(W_{k+1}/W_k)$ has lower limit at least zero and has
a fixed positive lower bound on all late nonempty steps.
Sum and use the boundedness of $W_k$.

The equality case is null. At the limit the analytic extension
for each mask has absolute Jacobian determinant
$q+\eta^2\|h_S\|^2\ge1+\kappa$. In a sufficiently small bounded
ball the finitely many extensions are injective individually
and have absolute determinant at least $b>1$. For $d>0$ small,
words with at most $dn$ nonempty symbols have count at most
\[
    \exp\big(n[-d\log d-(1-d)\log(1-d)+d|F|\log2]\big)< b^n
\]
with a strict gap in the exponential rate. Each prescribed
word staying in the ball costs at most the ball volume times
$b^{-n}$ in initial volume by change of variables. Pass to the
limit and use countably many balls, rational bounds and tail
times. This is the same density argument as in the cited proof.

Hence we can assume $c_0<2\kappa$. During a consecutive stretch
of empty masks, $W_{k+1}\le\lambda W_k$ for some $\lambda<1$
on all late steps having both ends in that stretch. Since $W_k$
is comparable with $A_k$, every such stretch starting at $k$
satisfies
\[
                \sum_{\text{stretch}} A_j^2\le C A_k^2 .     \tag{4}
\]
This includes its last empty vertex even if the following mask
is nonempty.

## 2. A barrier that can change the sign of its starting step

Set $e=h_0/\|h_0\|$. Choose a unit vector $v$ in $u_*^\perp$
perpendicular to $e$ with $v\cdot x_i>0$ for all ties. Such
a choice exists. For any two ties of opposite labels the
$e$ components have opposite signs by (1), so their $v$
components must have positive product by $x_i\cdot x_j>0$.
This works for the entire mixed set.

At a step of sign $s=\operatorname{sgn}a_k$ put
\[
 E_s=s e,\quad p=E_s\cdot u,\quad z=v\cdot u,\quad
 K_S=s h_S,\quad
 \rho_s=\min_{i\in F:\ y_i=s}\frac{v\cdot x_i}{E_s\cdot x_i},
 \quad l_s=\rho_s E_s-v .
\]
The letter $E_s$ denotes a unit vector. We have
\[
 E_s\cdot K_S>0,\qquad l_s\cdot x_i\le0,\qquad
                        l_s\cdot K_S>0 .                      \tag{5}
\]
The first follows from $h_0\cdot h_S\ge\|h_0\|^2$ and the
second from the definition of $\rho_s$. For the third take
any opposite-label tie $x_i=-a E_s+b v$, $a,b>0$.
Then $x_i\cdot K_S<0$ gives
$(v\cdot K_S)/(E_s\cdot K_S)<a/b$. By the positive inner
products with all label-$s$ ties, $a/b<\rho_s$.

At this pre-step and the next two vertices use subscripts
blank, prime and $+$, respectively. Put $A=|a_k|$,
$C=|a_{k+1}|$, $S=S_k$, $T=S_{k+1}$. By (1)–(2), at the
first step the label-$s$ gates increase and the others decrease,
where here and below only tied gates are being considered. Thus
\[
 \begin{split}
 K_T-K_S &= \sum_{i\in S\mathbin{\triangle}T} b_i x_i,\\
 u_+-u &= \eta\{(A-C)K_S-C(K_T-K_S)\}+O(A^2),\\
 A-C &= (1-q_k)A+\eta sH(u).
 \end{split}                                                   \tag{6}
\]
The orientation in $K_T$ here is still $s$.

Define the barrier at each pre-step using its **own** sign,
\[
             \Phi_s(u)=-z+\rho_s[p]_+
                         =\max(-v\cdot u,l_s\cdot u).
\]
We claim on a late tail
\[
                        \Phi_s(u)\le C_* A^2                  \tag{7}
\]
with a trajectory-dependent constant. At a start with
$\Phi_s(u)>0$ the following comparisons suffice.

* If $p\ge0$, then $sH(u)=K_S\cdot u\ge0$. For $z<0$ all
  opposite-label ties are off, so use the $h_0$ term and the
  nonnegative remaining terms. For $0\le z<\rho_s p$ use
  $E_s\cdot K_S>0$ and
  $E_s\cdot K_S+\rho_s v\cdot K_S>0$, the latter by (1)
  at a minimizing tie. Hence $A-C\ge\kappa A/2$ eventually.
  Test (6) against $l_s$ using (5). The barrier increases
  by at least $c A$ in two steps.
* If $p<0$, then $z<0$ and every tie with label $s$ is off.
  When $S$ is nonempty, $v\cdot K_S<0$ since each active
  tie contributes $-b_i x_i$ to $K_S$. Go forward **one**
  step. The next barrier, now with sign $-s$, is at least
  $-v\cdot u'$, which exceeds $-z=\Phi_s(u)$ by at least
  $c A$ eventually.
* In the remaining case $p<0$ and $S$ empty, test the pair
  against $-v$. Its product with $K_S$ is zero. For nonempty
  $T$ the barrier again gains at least $c A$ by (6) and
  the lower ratio bound. If $T$ is empty the loss is at most
  $C' A^2$.

Take common positive constants over both signs and the
finite masks for this fixed trajectory. Any consecutive
sequence of comparisons of the last, possibly losing type
costs at most $C_* A^2$ from its first start by (4), on
every prefix. This uses only the two empty pre-steps of
each comparison. If (7) fails sufficiently late, the barrier
stays positive up to the next strict gain. That gain exceeds
the entire allowance for the next sequence of losses since
the amplitude one or two steps later is $O(A)$ and $A\to0$.
Thus the values at successive strict-gain starts increase
and stay positive. If there is a last such gain, or none,
the remaining allowance still leaves a positive lower bound.
Either conclusion contradicts $\Phi_{\pm}(u_*)=0$. This
proves (7) without prescribing a single parity for comparisons.

## 3. The forced statuses

At either sign, $z\ge-C_*A^2$ by (7). For a missing tie
of label $-s$, write $x_i=-a E_s+b v$ with $a,b>0$.
Then $p\ge(b/a)z$, so
\[
 sH(u)\ge \left((b/a)E_s\cdot K_S+v\cdot K_S\right)z
                                              \ge -O(A^2).
\]
The coefficient is strictly positive by (5) applied at
the reversed orientation, since $b/a\ge\rho_{-s}$.
Thus $C/A\le1-\kappa/2$ eventually. In (6) the projection
on this missing input is strictly negative, since
$x_i\cdot K_S<0$ and the correction $K_T-K_S$ is a
nonnegative combination of inputs. Hence the gate is
still missing at the next step of sign $s$ with a
strictly smaller value. This would continue indefinitely,
contradicting its zero limit. Therefore every tied input
of label $-s$ is active at every sufficiently late
pre-step of sign $s$.

For a missing tie of label $s$ the same argument in the
other direction gives $sH(u)\le O(A^2)$. Indeed
$p\le-\rho_i z$ with
$\rho_i=(v\cdot x_i)/(E_s\cdot x_i)\ge\rho_s$,
and $v\cdot K_S-\rho_i E_s\cdot K_S<0$ by (5).
Hence $C/A\ge q-o(1)$. This missing input is active at
the next pre-step by the preceding conclusion, so its own
term is present in $K_T-K_S$. Put
\[
     d=\min_{i\in F} b_i\|x_i\|^2>0,\qquad
     D=\max_{i,S}|x_i\cdot h_S|>0 ,
\]
where $i$ ranges over the ties. Choose a fixed
$\kappa_0\in(0,1/4)$ with $2\kappa_0 D<d/4$.
If $\kappa<\kappa_0$, then $C/A>1-2\kappa_0$ eventually
at any such missing gate. Its pair displacement divided
by $\eta A$ is bounded above by
$2\kappa_0 D-(1-2\kappa_0)d+o(1)<0$. The same perpetual
decrease contradiction excludes all missing gates.
Thus the training mask stabilizes in this range, a null
event by [fixed-mask exclusion](ZERO-DIVERSITY-FINITE-DECISION.md#52-any-finite-limit-with-an-eventual-nonempty-fixed-mask-has-a-null-basin).

## 4. A finite potential at the other curvatures

Let $\kappa\ge\kappa_0$. By the
[middle-range bound](PERIOD-TWO-EXCLUSION.md#1-consecutive-magnitudes-in-the-middle-range),
at sufficiently small step all late ratios are below one
and arbitrarily close to $q$, uniformly after the allowed
tail resets. Indeed $4\eta B<\kappa_0$ suffices to use
that proof, which bounds $|A_{k+1}-q_k A_k|$ by
$(\eta B/4)(A_k+A_{k+1})$.

Use pairs with signs $+,-$. Write $X$ for the sum of
$b_i x_i$ over the **missing positive** ties at the positive
start, and $Y$ for the analogous unsigned sum over **missing
negative** ties at the negative middle. Thus by §3 the two
gradients are $h_F-X,h_F+Y$. Write $X',Y'$ for the next
pair's sums in this section. Between successive starts and
between successive middles the displacements divided by
$\eta$ times the respective starting magnitudes are
\[
     \kappa h_F-X-qY+\epsilon_1,\qquad
                -\kappa h_F-Y-qX'+\epsilon_2 .                \tag{8}
\]
For any fixed tolerance the errors are below it on a late
tail for all sufficiently small steps by the ratio estimate.
In particular the second comparison uses the **new** $X'$.

Use the function on the finite set of possible pairs
\[
    P(X,Y)=\tfrac12(\|X\|^2+\|Y\|^2)+qX\cdot Y
                                      -\kappa h_F\cdot(X-Y).
\]
Update first $X$ at fixed $Y$ and then $Y$ at fixed $X'$.
When the missing positive mask changes,
$(X'-X)\cdot(u_+-u)<0$ since each changed summand gives
a strict negative term. In particular $X'\ne X$.
By (8),
\[
 P(X',Y)-P(X,Y)>
        \tfrac12\|X'-X\|^2-\|X'-X\|\,\|\epsilon_1\| .
\]
The identical expansion for the missing negative mask
uses the second displacement in (8) and $\epsilon_2$.
Choose both tolerances below a quarter of the minimum
positive distance between distinct possible sums for each
coordinate. Both updates are then nondecreasing, with
strict increase on every change. Consequently the masks
are eventually two-periodic.

If $X=Y=0$ the mask is fixed. Otherwise the difference of
the two limiting gradients is $X+Y$, with positive inner
product against every tied input. The first gradient has
both signs among those inner products by (1), so the two
gradients are linearly independent. The
[two-step derivative test](PERIOD-TWO-EXCLUSION.md#4-null-basin-for-two-alternating-masks)
gives a null basin. In that test the determinant of the
two-step derivative minus the identity, restricted to the
readout and the two gradient directions, is $\eta^4$ times
their positive Gram determinant. There is an eigenvalue
above one, and the local cone and slice argument applies
to the analytic extensions of those two masks.

Only finitely many choices of $J,F$ occur for the fixed
data. All step thresholds used before the tail resets can
therefore be taken simultaneously. This proves the theorem.

## 5. A family with arbitrarily many ties

Fix an integer $r\ge2$, put $n=r(r+1)$, $b=(2r+1)n$, and
use the ray $u=(-b,r+1,r)$. For all sufficiently large $L$
its probe preactivation is positive and its tied inputs are
\[
 x_j=(1,n+rj,n-(r+1)j),\qquad
                 -r-1\le j\le r-1,\qquad j\ne0 .
\]
These are exactly the integer solutions on the grid by
coprimality and the two lower coordinate bounds. The excluded
$j=0$ is on the diagonal. There are $2r$ ties of both labels.

Define $T_L=\sum_{c_i=L}u\cdot x_i$ and
$R_L=-\sum_i y_i[u\cdot x_i]_+$. All top gates are positive
for large $L$ and
\[
 T_L=\tfrac{3r+1}{2}L^2+O_r(L),\qquad
 R_L=L^3/6+O_r(L^2).
\]
Indeed the full signed input sum has coordinates
$L,-L(L^2-1)/6,L(L^2-1)/6+L(L+1)/2$, by pairing the
transposed inputs and adding the $p=0$ row. Only a fixed
finite triangle of nonpositive gates is removed.
Hence $\varepsilon=L T_L/(L T_L+R_L)$ is in $(0,1)$
and makes the ray balanced. The gradients multiplied by
$2L^2 T_L/\varepsilon$ are
\[
 T_L \sum_{i\in J\cup S}y_i x_i+R_L\sum_{c_i=L}x_i .
\]
Dividing by $L^5$ gives the limit $(0,-r/4,(r+1)/4)$
for every mask, since the top vector is
$(L,L(L-1)/2,L^2)$. Its projection at $x_j$ is
$(n-(r^2+(r+1)^2)j)/4$, strictly of label sign for
every listed $j$. Thus (1) holds simultaneously for all
masks for sufficiently large $L$ at each fixed $r$.

## 6. Exact checks

Run [the replay](verify_o8_tied_mask_potential.py) with
`python -B verify_o8_tied_mask_potential.py`. The following
instances use the original grid and have nonnegative probe
preactivation.

| Length | Diversity | Ray | Ties |
|---:|---:|---|---:|
| 6 | $6/7$ | $(32,-2,-5)$ | 2 |
| 8 | $24/25$ | $(18,-1,-2)$ | 3 |
| 9 | $648/757$ | $(-9,2,1)$ | 4 |
| 14 | $7/9$ | $(46,-2,-3)$ | 5 |

The replay checks all 60 masks on these instances and 56
nontrivial gradient pairs. There are 4,080 exact potential
comparisons, including 522 with both coordinate gains strict.
It also checks the linear part of the barrier on sample
displacements, including 303 one-step comparisons, and the
two extreme projection tests in §5 for $2\le r\le12$ at
$L=4(r+1)(2r+1)$. These calculations test the algebra.
They make no assertion about realizing a mask sequence by
a logistic trajectory or about a numerical step threshold.
