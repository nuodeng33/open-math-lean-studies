# O8 — one small eigenvalue and a fast multiplier strictly inside the unit circle

Use the original simultaneous logistic update at fixed finite width
and an absolutely continuous initialization. Take
\[
 L=4,\quad 0<\varepsilon<28/55,\qquad
 L=5,\quad 0<\varepsilon<110/239,\qquad
 L=6,\quad 0<\varepsilon<16/37
\]
as three alternative data ranges. On a trajectory with exactly
two survivors whose parameters converge to finite limits, use
the [step-scaled Gram matrix](CONVERGENT-PAIR-CURVATURE.md)
\[
 Q=\frac{\eta}{4}\sum_i\omega_i z_{\cdot i,*}z_{\cdot i,*}^\top,
 \qquad z_{ji,*}=[u_{j,*}\cdot x_i]_+,\qquad
                   \sigma=\lambda_{\min}Q,\quad \theta=\lambda_{\max}Q .
\]

**Theorem.** Fix positive constants $\theta_0,\delta$ with
$\theta_0\le 2-\delta$, and $0\le K<\infty$. At every sufficiently
small fixed positive step, the above convergent two-survivor
event subject to
\[
     Q_{12}>0,\qquad 0\le\sigma\le K\eta,\qquad
                     \theta_0\le\theta\le 2-\delta                    \tag{1}
\]
is null at **all three lengths**. The step bound may depend on
the data, width and displayed cutoffs. There is no lower bound on
the positive overlap and no upper bound on unscaled activations
independent of the step. Rank one and $\theta=1$ are allowed.

Write $g=\min(\theta_0,\delta,1/2)$, so $|1-\theta|\le1-g$.
Constants $C,k>0$ may change and depend on the fixed data and
cutoffs. A time error $o_i(1)$ tends to zero on the actual
trajectory at the actual fixed step. Later tail starts may
depend on the trajectory.

## 1. Two cones and an individual estimate

Discard finite-time ties and readout zeros by
[finite-time absolute continuity](ZERO-DIVERSITY-FINITE-DECISION.md)
and reset after the last death. Use $a,A=\|a\|,w=u-u_*,h=\eta H$
from [the curvature proof, §§1–2](CONVERGENT-PAIR-CURVATURE.md).
Both readouts tend to zero, both hidden limits are balanced and
both strict sets are nonempty by overlap. In particular
\[
   d_a=a'-a=-Qa+h+e,\qquad \|e\|=o_i(A),\quad
   \|h\|\le C\eta\|w\|,\quad \|\Delta h\|\le C\eta^2 A,\quad
   \|\Delta w\|\le C\eta A .
\]
The last three bounds also hold row by row. The proof of
[the inverse-free drift, §1](NEARLY-SINGULAR-PAIR.md#1-a-tail-inequality-valid-at-zero-minimum-eigenvalue)
applies with $I-Q/2\succeq(\delta/2)I$. Indeed for
$F=a\cdot h-a^\top Q a/2$ the quadratic term in $\Delta F$ is
$d_a^\top(I-Q/2)d_a$. With $\|e\|\le\eta^2 A$, the other terms
except $a\cdot\Delta h$ cost at most
$\delta\|d_a\|^2/4+C\eta^4 A^2$. The block lower bound (6) of the
curvature proof on $\sum a\cdot\Delta h$ gives, for a fixed block
length, $\Delta_{\rm block} F\ge k\sum(\|d_a\|^2+\eta^2 A^2)$.
Thus $F\le0$ since $F\to0$. Using $-F\le A(\|d_a\|+\|e\|)$ and
grouping blocks as in that drift proof gives
\[
  A_n^2+\|w_n\|^2\le C(-F_n)/\eta,\qquad
                  -F_{n+r}\le C e^{-k\eta r}(-F_n).                 \tag{2}
\]

Write $a=xv_s+yv_f$ in a slow, fast orthonormal eigenbasis of
$Q$. With $R^2=x^2+\|w\|^2$,
\[
     |R'-R|+|y'-(1-\theta)y|\le C\eta(R+|y|).
\]
The tail stays in one of the two cones
\[
        R\le C'\eta |y|\quad\text{or}\quad |y|\le C'\eta R .
\]
For $r=|y|/R$ between $C'\eta$ and $1/(C'\eta)$ the increasing
upper comparison $((1-g)r+C\eta(1+r))/(1-C\eta(1+r))$ is at
most $(1-g/2)r$ for large fixed $C'$ and small step. The lower
exit persists. A zero denominator $R$ belongs to the fast cone.

In the fast cone $A\asymp |y|$, $\|h\|\le C\eta^2 A$ and
$y'/y=1-\theta+O(\eta^2)$. Hence $A_{n+r}\le C e^{-kr}A_n$.
In the slow cone, (2) and the bound on $h$ give
\[
         kR^2\le -F/\eta\le C(|x|R+\eta R^2)
\]
since $\theta y^2/\eta\le C\eta R^2$. Thus $A\asymp |x|\asymp R$,
$x'/x=1+O(\eta)$ and $A_{n+r}\le C e^{-k\eta r}A_n$.
Set $p=1$ in the fast cone and $p=\eta$ in the slow cone.

We give the refinement needed even when one row is very small.
Let $v$ be the selected eigenvector, $v^\perp$ the other,
$a=Xv+Y_0v^\perp$, $c=|v_1v_2|=Q_{12}/(\theta-\sigma)>0$,
and $U_n=\sup_{i\ge n}|Y_{0,i}/X_i|$. Summing the individual
hidden steps toward the endpoint gives
$|h_{j,n}|\le C\eta^2\sum_{i\ge n}|a_{j,i}|$. Therefore
\[
 |(v^\perp)^\top(h_n+e_n)|\le C(\eta^2/p)(c+U_n)A_n,
 \qquad \|h_n+e_n\|\le C(\eta^2/p)A_n
\]
on taking $\|e_n\|\le c\eta^2 A_n$ and using
$\sum_j|v_jv^\perp_j|=2c$. The absolute multipliers have a gap
at least $g/2$. In the slow cone divide the $Y_0'$ recurrence
by $|X'|$ and take upper limits. In the fast cone use instead
\[
  (1-\sigma)|Y_0/X|
       \le |X'/X|\,|Y_0'/X'|+C(\eta^2/p)(c+U_n)
\]
and $|X'/X|\le1-g+C\eta^2$. Neither comparison needs division
by $1-\theta$. Absorbing gives $U_\infty\le C c\eta^2/p$.
Hence on a later tail, with $\lambda$ the selected eigenvalue
of $Q$,
\[
  A_j:=|a_j|\asymp |v_j| A,\qquad
  a'_j/a_j=1-\lambda+O(\eta^2/p),\qquad
  A_{j,n+r}\le C e^{-kpr} A_{j,n}.                              \tag{3}
\]
Indeed $|v_j|\ge c$, the unselected term costs
$O(c\eta^2 A/p)$, and the individual future sums now bound the
error on row $j$ by $C(\eta^2/p)A_j$.

## 2. The fast cone is null

The fast multiplier $1-\theta$ can have either sign. Apply the
[fast word proof, §§4–5](CONVERGENT-PAIR-CURVATURE.md#4-volume-and-the-required-mask-count)
with the following slice change. Fix only the fast readout
coordinate initially, retaining the slow one and all six hidden
coordinates. At a reference endpoint the block diagonal part
of the derivative contracts the fixed coordinate by at most
$1-g$ and has least expansion at least $1-K\eta$ on the retained
space. All permitted mask derivatives on a sufficiently small
convex ball differ from this block diagonal operator by at most
$C\eta$, by (4) of that proof. For two states in the ball
using the same mask with fixed difference no larger than the
retained difference, the retained norm after the step is at
least $1-C'\eta$ times the old retained norm. The new fixed
difference is at most $1-g+C'\eta$ times it. This follows by
integrating the common analytic extension on the joining
segment. The cone persists. Thus over $n$ prescribed masks the
retained output has an inverse on this slice of Lipschitz
constant at most $(1-C'\eta)^{-n}$.

As in that proof put $p_j=1$ without training ties at the
limit, $p_j=2$ otherwise. The hidden terminal tube for an upper
decay ratio $d<1$ has volume $O(d^{(p_1+p_2)n})$ on a bounded
localization by (3) and summation. The extra retained coordinate
costs only a bounded factor. Choose $\zeta>0$ so small that
$4(L+1)^2(2\zeta)^2<1/2$. For $|1-\theta|<\zeta$ take
$d=2\zeta$ by (3), using the full $4(L+1)^2$ mask bound per
step from the curvature proof. Otherwise $r=|1-\theta|$ is in
$[\zeta,1-g]$ and (3) gives fixed or alternating signs and
magnitude ratios $r+O(\eta^2)$. These, vanishing logits, balance
and the bound on individual future sums are precisely the inputs
to the fixed and alternating mask counts in §5 there. The rate
per tied row is at most $\tfrac32\log(1/r)$, with zero rate for
untied rows. Taking a rational upper ratio $d=r+O(\eta^2)$,
the tube exponent plus these word rates is strictly negative
with uniform slack, absorbing the $O(\eta)$ inverse volume rate.
The countable localization of §6 there applies with the basis
chosen once per derivative ball. This proves nullity.

## 3. A single switching row on the slow cone

Both readout signs stabilize by (3). They are opposite, since
$Q_{12}>0$ and $a$ is within $O(c\eta A)$ of the slow line.
Use [the fixed-sign classification](TWO-BOUNDED-OVERLAP.md#1-classification-before-volume-estimates)
with the zero-slope case removed by (3) exactly as in
[the separated proof, §3](SEPARATED-PAIR-SCALES.md#3-the-common-ratio-to-error-of-order-step-squared).
In detail an exit from the neutral side overshoots by
$o_i(\eta A_j)$, the next step restores at least $k\eta A_j$,
and the remaining adverse motion is $o_i(\eta A_j)$ by the
individual exponential bound at fixed step. Each changing row
requires a negative readout. Thus **at most one row changes**,
and it has just one recurring gate. Number this row first when
present. Its fraction is among $1/10,1/2,2/3,9/10,1/18$.

Orient by the readout signs, so $G$ is $Q$ conjugated by their
diagonal matrix. The oriented masked half-gradient in hidden
block $j$ is $w_j^0$ on a fixed row, and on the changing row is
$w_1^0+\tau c(x)e_1$, with $w_1^0\perp e_1$, unit gate normal
$e_1$, $\tau>0$ and
\[
 Z=e_1\cdot(u_1-u_{1,*}),\qquad S=A_1,\qquad
 x=Z/(\eta\tau S),\qquad c(x)=\alpha-\mathbf1_{\{x>0\}}.
\]
Here $x$ now denotes the gate coordinate. The classification
gives $b_j=\|w_j^0\|>0$ and $\|\tau c(x)e_1\|<2b_1$ uniformly
over this finite data. Write
\[
 U=(A_1,A_2)^\top,\quad D_j=-w_j^0\cdot(u_j-u_{j,*})/b_j,\quad
 Y=(U,D),\quad B=\operatorname{diag}(b_1,b_2),\quad
 P=I-\begin{pmatrix}G&\eta B\\\eta B&0\end{pmatrix},\quad
 q=(1,0,0,0)^\top.
\]
Summation of $D'_j-D_j=-\eta(b_j+o_i(1))A_j$ gives
$0<D_j\le C A_j$ by (3), so $\|Y\|\asymp A$.
For a changing row, the actual normal and readout equations
on a late tail give
\[
 \begin{split}
    (S'/S)x'&=x+c(x)+o_i(1),\\
    Y'&=PY+\eta^2\tau^2 c(x)x S q+o_i(S).
 \end{split}                                                       \tag{4}
\]
This is the linearization in §1 of the curvature proof using
the actual mask, with the normal contribution shown explicitly.
At fixed positive overlap $S\asymp_{\rm path} A$ by (3), so
all time errors can be made arbitrarily small in these units.
Since $S'/S=1+O(\eta)$, a late crossing followed by noncrossing
steps gives $x\in[\alpha-1-O(\eta),\alpha+O(\eta)]$ eventually.
Indeed at a crossing the numerator is bounded by the corresponding
translation up to vanishing errors. At a noncrossing step in
$[-2,2]$ the absolute value drops by at least half the smaller
translation. For two fixed masks put $S=A$ and omit the
normal equation and term.

### A projection estimate at scale S

The matrix $P$ has one eigenvalue $\mu=1-\theta+O(\eta)$ of
absolute value at most $1-g/2$, one eigenvalue $l=1-d$ with
$k\eta\le d\le C\eta$, and two eigenvalues in $(1,1+C\eta]$.
The same holds for $P^\sharp=P-\eta^2\tau^2\nu qq^\top$ with
$\nu=\alpha(1-\alpha)/2$. Indeed for either readout block
$G_*$ the small root solves
$d=\lambda_{\min}(G_*+\eta^2B^2/d)$, whose right side is
continuous decreasing from infinity and at $d=C\eta$ is at most
$K\eta+O(\eta^2)+\eta\|B\|^2/C$. It is at least
$\eta^2\min b_j^2/d$. The remaining claims follow by comparison
with the block diagonal matrix and inertia as in
[the nearly singular proof, §3](NEARLY-SINGULAR-PAIR.md#3-a-componentwise-estimate-on-the-slow-cone).
For inertia, the quadratic form $u^\top G_*u+2\eta u^\top Bv$
becomes $2\eta u^\top B\tilde v$ by translation of $v$ linear
in $u$, also when $G_*$ has a kernel.

For either matrix $P_*$ take $l,d,\mu$ for that matrix.
By (4), $\|Y'-P_*Y\|\le C\eta^2 S$ on a late tail. Each
expanding eigenprojection of $Y$ is $O(\eta S)$ by summing its
recurrence backwards, using $\sum_{r\ge0}S_{i+r}\le C S_i/\eta$.
The fast projection is $O(\eta^2 S)$ eventually by dividing
its forward recurrence by $S'$ since $S'/S=1+O(\eta)$ and
$|\mu|\le1-g/2$. Multiplying the projections by their eigenvalue
differences from $l$ gives
\[
     \|Y'-lY\|\le C\eta^2 S,\qquad
            S'/S=l+O(\eta^2),\quad A'/A=l+O(\eta^2).               \tag{5}
\]
For fixed masks use the norm of $U$ for both ratios. These
constants are uniform even when $S/A$ can be arbitrarily small.

## 4. The fast component in nonsymmetric returns

Use $\alpha>1/2$ by reversing the normal and swapping sides if
necessary. Work with $P^\sharp$ and its $l,d,\mu$ in this
section. The fast component of the readout can contribute at
order $\eta^2$ to the individual ratio. We compute its effect
to one further order for the return map.

Extend $\Phi(x)=(x^2-(2\alpha-1)x)/2$ on
$[\alpha-1,\alpha]$ periodically with period one. The endpoint
values agree, giving a Lipschitz function. Set
\[
 \phi(x)=\Phi(x+\alpha)-\Phi(x),\qquad
       J_\mu(x)=\sum_{r\ge1}\mu^{r-1}\phi(x-r\alpha).
\]
These functions are uniformly bounded and Lipschitz, and
$J_\mu(x+\alpha)=\phi(x)+\mu J_\mu(x)$. On the representative
interval $\phi(x)=c(x)x+\nu$ by expanding the square. The identity
holds up to $O(\eta)$ on the actual enlarged interval. Also
$x'=x+\alpha+O(\eta)$ modulo one. Thus on a sufficiently late tail
\[
  Y'=P^\sharp Y+\eta^2\tau^2 S q\,\phi(x)+O(\eta^3 S),
        \qquad \phi(x)=\Phi(x')-\Phi(x)+O(\eta).                    \tag{6}
\]

Each expanding projection is now $O(\eta^2 S)$. Indeed for an
expanding eigenvalue $\lambda$ the backward weights
$\lambda^{-r-1} S_{i+r}$ have total variation $O(S_i)$ by
$\lambda=1+O(\eta)$, $S'/S=1+O(\eta)$ and the individual future
sum. Summation by parts in (6) bounds the weighted sum of
$\phi$ by $C S_i$, including the $O(\eta)$ errors. The remaining
third-order errors sum to $O(\eta^2 S_i)$.

Let $w_f$ be a unit fast eigenvector of $P^\sharp$ and
$\gamma=(w_f^\top q)^2\in[0,1]$. Divide its recurrence by
$S'$. Since $w_f^\top Y/S=O(\eta^2)$, replacing $S/S'$ by one
costs $O(\eta^3)$. Subtracting
$\eta^2\tau^2(w_f^\top q)J_\mu(x)$ from $w_f^\top Y/S$ leaves
a scalar recurrence of multiplier $\mu$ and error $O(\eta^3)$
by the shift identity. Hence on a later tail
\[
             w_f^\top Y/S=\eta^2\tau^2(w_f^\top q)J_\mu(x)
                                     +O(\eta^3).
\]
Project $Y'-lY$ in (6) onto $q$. The expanding components of
$(P^\sharp-lI)Y$ contribute $O(\eta^3 S)$, and we may use
$\mu-1$ in place of $\mu-l$ on the fast one at that accuracy.
Consequently
\[
 \begin{split}
   \Psi(x)&=\phi(x)+(\mu-1)\gamma J_\mu(x),\\
   S'/S&=1-d+\eta^2\tau^2\Psi(x)+O(\eta^3),\\
   x'&=f_{c(x)}(x)+O(d^3),\qquad
        f_c(z)=\frac{z+c}{1-d+\eta^2\tau^2\Psi(z)} .                \tag{7}
 \end{split}
\]
The time error in the first line of (4) can be taken below
$d^3$. The periodic function $\Psi$ is fixed for this trajectory
and uniformly Lipschitz, including across its corners.

### Noncentral fractions

We record why [the rational return proof, §§3–4](RATIONAL-SWITCH-RETURN.md#3-a-return-section-near-a-rational-rotation)
applies to (7). For each **prescribed** translation $c$ on a
fixed bounded interval, $f_c(z)=(z+c)(1+d)+O(d^2)$ and every
secant slope is $1+d+O(d^2)$, by the uniform Lipschitz bound
and $d\asymp\eta$. These secant bounds replace derivative
estimates throughout. For $\alpha=p_0/r$ in lowest terms with
$2p_0-r>1$, put $h_0=p_0-(r+1)/2>0$ and $M=(h_0+1)/h_0$.
The rotation grid and representative interval then give entries
$0<x\le(h_0+1)d+O(d^2)$ as in that proof. The prescribed
$r$-step word on $(0,1/r)$ and its prefix through the test time
$j_*$, $j_*p_0\equiv-1\bmod r$, have maps
\[
          T(z)=z+d(rz+h_0)+O(d^2),\qquad H(z)=z-1/r+O(d).
\]
Their secants are $1+rd+O(d^2)$ and $1+O(d)$. The strict sign
margins, growth of complete-block starts and departure at
$j_*$ therefore give $N=N_0+O(1)$ complete blocks followed by
$j_*$ steps, where $N_0=\lfloor\log M/(rd)\rfloor$. Their
length and full word are fixed by $N$.

Over these $O(1/d)$ steps the accumulated error is $O(d^2)$
by bounded secant products. The secants of $H\circ T^N$ on the
entry interval are $M+O(d)$, and changing $N$ by one changes
$H(T^N(0))$ by $(h_0+1)d+O(d^2)$ there. Thus the normalized
return $u=x/((h_0+1)d)$ obeys
\[
   \widehat u=Mu+\vartheta+(N-N_0)+O(d),\qquad
   \vartheta=H(T^{N_0}(0))/((h_0+1)d)=O(1),
   \qquad 0\le u,\widehat u\le1+O(d).
\]
The phase is fixed along each path. The rational weak word
bound of §4 there and [the physical count](COUPLED-RATIONAL-RETURNS.md#3-from-returns-to-physical-word-counts)
give logarithmic word rate at most $(1+\xi)d$ for any fixed
$\xi>0$ and sufficiently small step. In particular the finite
phase cover only needs the displayed vanishing error and a
uniform phase bound. It does not constrain the distribution
of the additional parameters $\mu,\gamma$.

### The central odd fraction

Here $\alpha=2/3$. For the positive word of length three the
unperturbed positions from $0^+$ are
$(z_0,z_1,z_2,z_3)=(0,-1/3,1/3,0)$. Write
$\kappa=\eta\tau/d$ and
\[
             H_*=\sum_{j=0}^2 z_{j+1}\Psi(z_j).
\]
Uniformly near the positive word interval $[0,1/3]$, the
continued positive block has expansion
\[
     T_+(z)=z+3dz-3\Theta d^2+O(d^2|z|+d^3),\qquad
                   \Theta=\tfrac19+\kappa^2 H_*/3 .               \tag{8}
\]
Indeed the second-order term of each step is
$d^2(z+c)(1-\kappa^2\Psi(z))$. The affine contribution at zero
is $3z_1+2z_2+z_3=-1/3$ and the extra contribution is
$-\kappa^2 H_*$. The second coefficient is uniformly Lipschitz
since $\kappa$ is bounded and there are just three steps.

The three $\phi(z_j)$ values are $(1,-1,0)/9$. Thus
$\sum z_{j+1}\phi(z_j-r\alpha)$ cycles through $(1,1,-2)/27$
for $r=1,2,3$ repeated. Summing the series gives
\[
  27 H_*=-2-\gamma\,\frac{(1-\mu)(1+2\mu)}{1+\mu+\mu^2}
              \le0 .                                             \tag{9}
\]
At $\gamma=0$ the value is $-2$, at $\gamma=1$ it is
$-3(1+\mu)/(1+\mu+\mu^2)$, and the expression is affine in
$\gamma$. In particular $\Theta\le1/9$ with a uniform finite
lower bound, also for negative fast multipliers.

The negative block has first-order formula
$T_-(z)=z+d(1+3z)+O(d^2)$. Thus the departures in
[the odd proof, §3](ODD-SWITCH-RETURN.md#3-which-words-can-occur)
are unchanged. A backward segment ends at $d+O(d^2)$ after
one negative block. By (8)–(9) the next segment must be forward,
since from that reset the positive-block increment is at least
$k d^2$ until forward departure. Any forward segment starts
at most $d+O(d^2)$ after a reset. Using
$T_+(z)\le(1+3d+Cd^2)z+Cd^2$ for positive starts, it needs at
least $(\log(1/d)-O(1))/(3d+O(d^2))$ complete blocks.
The [weighted group count](COUPLED-RATIONAL-RETURNS.md#3-from-returns-to-physical-word-counts)
therefore gives rate at most $(2+\xi)d$. Explicitly the sums
of weights $\exp(-\lambda n)$ for physical lengths $n$ of
forward and backward segments are $O(d^{1+\xi/4})$ and
$O(1/d)$ for rational $(2+\xi/4)d<\lambda<(2+\xi/2)d$.
A group through the next forward segment has weight sum below
one. Unfinished groups have only polynomially many prefixes,
and eventually periodic tails are counted separately.

## 5. Symmetric returns at finite fast curvature

Take $\alpha=1/2$ and **uncorrected** $P,l,d$ from §3.
Use the dyadic words $W_1(s)=s$,
$W_{2N}(s)=W_N(s)W_N(-s)$, where $s$ denotes the normal sign.
In $(Y,Z)$ coordinates their linear products have the form
\[
 \begin{pmatrix}P_N&s a_N\\s b_N^\top&d_N\end{pmatrix},
 \quad P_1=P,\quad a_1=b_1=-\eta\tau q/2,\quad d_1=1 .
\]
Here $b_N$ is a product column, distinct from the gradient
norms in §3, and $d_N$ is a scalar entry. Use dyadic levels
with $p_N=Nd\le t_0$, for a sufficiently small fixed cutoff
$t_0$. Multiplication gives
\[
 P_{2N}=P_N^2-a_Nb_N^\top,\quad d_{2N}=d_N^2-b_N^\top a_N,\quad
 b_{2N}=(d_N I-P_N)b_N,\quad a_N=\pm b_N ,
\]
so $P_N$ is symmetric.

### The product column away from the fast direction

As in [the separated proof, §§5 and 7](SEPARATED-PAIR-SCALES.md#5-one-symmetric-row-without-a-common-time-scale),
\[
      F_N:=\|b_N\|\le C\eta,\qquad
       \|P_N-P^N\|+|d_N-1|\le C N\eta^2 .                         \tag{10}
\]
For clarity each full one-step matrix has norm at most $1+C\eta$.
Telescoping against $\operatorname{diag}(P,1)^N$ first gives
error $O(N\eta)$. For $N\ge2$ the power $P^N$ is positive
semidefinite with norm at most $1+C N\eta$, so
$\|d_N I-P_N\|\le1+C N\eta$. The first doubling costs at most
a fixed factor. The dyadic sum of $N\eta$ is bounded, giving
the column bound. The maximum of the two errors in (10) at
$2N$ is at most $2e^{C N\eta}$ times the previous maximum plus
$C\eta^2$. Dividing by $2N$ and summing proves (10).

Let $\Pi$ project onto the three eigenvectors of $P$ other
than the fast one. Then
\[
               \|\Pi b_N\|\le C\eta^2\qquad(N\ge2).              \tag{11}
\]
Indeed $\|\Pi(I-P^N)\|\le C N\eta$ and $\Pi$ commutes with
$P^N$, so
\[
 \|\Pi b_{2N}\|\le C N\eta\|\Pi b_N\|+C N\eta^2 F_N .
\]
At $N=1$ the bound is $O(\eta^2)$. Choose $t_0$ so small
that $C N\eta\le1/2$ uniformly, using $d\ge k\eta$. The
second term is $O(\eta^2)$, proving (11). All constants here
can first be taken uniform for $N\eta\le1$.

The fast eigenvalue $\mu$ of $P$ has $|\mu|\le1-g/2$.
Shrink $t_0$ so that $\mu^N$ remains separated in absolute
value by a fixed gap from all three other powered eigenvalues.
The selected power $l^N$ has gap at least $k p_N$ from the
two expanding powers. Thus $P_N$ has a selected eigenvalue
$l_N=l^N+O(N\eta^2)$ with unit eigenvector $v_N$, and
$d_N-l_N\asymp p_N$. For any unit vector $w$ in an orthonormal
basis of the three other eigenvectors of $P_N$ put
$g_w=|\lambda_w-l_N|$, with $\lambda_w$ its eigenvalue.
There are two larger eigenvalues at distance at least $k p_N$,
and one fast eigenvalue below $l_N$ with
$l_N-|\lambda_w|\ge k>0$.

For $N\ge2$ and either of the two larger eigenvalues,
$|w^\top b_N|\le C\eta^2$. Indeed the projection of $w$ on the
fast line of $P$ is $O(N\eta^2)$ by projecting its eigenvector
equation onto that line and using (10) and the fixed gap.
Now use (11). Consequently for $N\ge2$
\[
   \sum_{w\perp v_N}\frac{|w^\top b_N|^2}{g_w}\le C\eta^2,\qquad
   \sum_{w\perp v_N}\frac{|w^\top b_N|^2}{g_w^2}\le C\eta^2 .    \tag{12}
\]
The fast term uses only $F_N\le C\eta$ and its fixed gap.
The other terms use $p_N\ge k\eta$. This retains the fast
gap even at the first few doubled levels.

### Relative control and a crossing estimate

Suppose a tail concatenates length-$N$ words. Use $+$ for
the next block start and $s=\operatorname{sgn}Z$. Equations
(4)–(5), or the original linearization through each block, give
\[
 Y_+=P_N Y+s a_N Z+o_i(A),\quad Z_+=d_N Z+s b_N^\top Y+o_i(A),
              \qquad A_+/A=l_N+O(N\eta^2).                      \tag{13}
\]
Only finitely many levels are used at fixed step. Write
$T_N=-b_N^\top Y$, $t_N=|b_N^\top v_N|$,
$z_*=\limsup |Z|/A$ on the aligned starts. This upper limit
is finite by the representative interval in §3. For $N\ge2$,
\[
          \limsup |w^\top Y|/A\le C|w^\top b_N| z_*/g_w .        \tag{14}
\]
For the fast direction divide the recurrence by $A_+$ and use
the absolute gap. For the two larger multipliers rearrange to
bound $\lambda_w |w^\top Y|/A$ by
$(A_+/A)|w^\top Y_+|/A_++|w^\top b_N||Z|/A+o_i(1)$.
Taking upper limits proves (14), since $N\eta^2=o(p_N)$
uniformly as the step decreases.

The normal equation rearranged backwards gives, by (12)–(14),
\[
        k p_N z_*\le C t_N+C\eta^2 z_*,\qquad
                  z_*\le C t_N/p_N .
\]
If $t_N=0$ this implies $T_N/A\to0$. Otherwise the norm of
the part of $Y/A$ off the selected line has upper limit at most
$C\eta z_*$ by the second sum in (12), hence is $O(\eta)$
since $t_N\le C\eta$. The contribution of that part to $T_N/A$
has upper limit at most $C\eta^2 z_*\le C\eta t_N$ by the
first sum. Because $\|Y\|\asymp A$, eventually
\[
                         |T_N|\asymp t_N A .                     \tag{15}
\]
The constants in (15) are uniform. The time of entry need
not be uniform.

We induct on attained levels with $T_N>0$ and a positive
lower limit for $T_N/A$ at this fixed step and endpoint.
At level one $T_1=(\eta\tau/2)S$, so this holds by (3).
Also $T_{1,+}/T_1=l+O(\eta^2)$ by (5) and
\[
         T_2=(\eta\tau/2)(S-q^\top P Y)
                         =(\eta\tau/2)(d+O(\eta^2))S
\]
by (4)–(5). This proves the induction statement if level two
is attained. At any attained $N\ge2$ satisfying the induction
statement we have $t_N>0$ and (15).

If the block signs eventually stop changing the word is
eventually periodic. Otherwise a late change improves the
bound on $|Z|/A$ to $C t_N$, **without** the factor $1/p_N$.
Indeed (13) has normal numerator $d_N Z-sT_N+o_i(A)$ with
$d_N>0$. A change of sign gives $|Z_+|/A_+\le C_1t_N$.
On a nonchanging step,
\[
          |Z_+|/A_+\le (1+C p_N)|Z|/A-k t_N
\]
by the lower bound in (15), taking the time error small
compared with $t_N$. Fix $C_1$ first and decrease $t_0$ so
$C t_0 C_1<k$. Thus the improved bound persists. The bounds
used to choose $C_1,k$ are uniform for all sufficiently small
cutoffs. In particular $z_*\le C t_N$.

Multiply (14) by each actual gap and the corresponding
$|w^\top b_N|$, then sum. On a later aligned tail this yields
\[
        |b_N^\top(P_N-l_N I)Y|\le C\eta^2 t_N A .
\]
The doubling identity gives
$T_{2N}=(d_N-l_N)T_N+O(\eta^2 t_N A)$. Thus positivity and
a positive lower ratio to $A$ persist at every attained doubled
level. Also (13) and $|Z|\le C t_N A$ give
\[
            T_{N,+}/T_N=l_N+O(\eta^2)+o_i(1)
                               =l^N+O(N\eta^2)+o_i(1).
\]
All divisions by small translations are on tails at the fixed
endpoint and step. The induction uses these estimates at the
current alignment before restricting to the next one.

### Opposite pairs and the count

At each such level let $x=Z/T_N$ and $\beta=l^{-N}$. Including
level one by its direct formula,
\[
  x_+=\frac{d_N x-\operatorname{sgn}x+o_i(1)}
                 {\beta^{-1}+O(N\eta^2)+o_i(1)},\qquad
  x_+=\beta(x-\operatorname{sgn}x)+O(N\eta^2)+o_i(1)
                                         \quad (|x|\le3).
\]
The first formula is unrestricted. Since $\beta-1\asymp p_N$
and $N\eta^2=O(\eta p_N)$, the
[opposite-pair argument](COUPLED-SYMMETRIC-RETURN.md#5-producing-opposite-pairs-of-blocks)
applies after choosing $t_0$ small, then $\eta$ small and
resetting late. In particular a sign change enters
$|x|\le1+2(\beta-1)$, any subsequent repeat gives a start
with $|x|<1/4$, and this latter interval is invariant under
two steps with opposite signs inside each pair. If signs
alternate already, they pair directly. Hence barring periodic
tails one attains the largest dyadic level with $Nd\le t_0$.

There $t_0/2<Nd\le t_0$, so $\beta$ is in a compact subinterval
of $(1,\infty)$. By [the weak scalar bound](WEAK-RETURNS-AND-CURVATURE.md#1-a-scalar-bound-without-an-arithmetic-test)
the exact map on bounded starts has $O_\beta((j+1)\beta^j)$
length-$j$ words even at repeated ties. Choose a finite block
length with count below $\beta^{(1+\xi/2)j}$. The same list
works for nearby parameters with small enough errors by
closedness of the weak inequalities on bounded states and a
subsequence argument. Preserve strict slack and take a finite
cover. Each sign specifies $N$ physical steps. As
$\log(\beta)/N=d+O(d^2)$, the physical rate is at most
$(1+\xi)d$ for any fixed $\xi>0$ after the cutoff choices.
Periodic words can be listed separately.

## 6. A hidden slice using only the slow readout in the cross term

We need inverse volume cost $O(\eta^2)$ per step in logarithmic
units. The fast readout has uniform damping. Use one cross
term on the slow readout as follows.

At a reference endpoint let $v,f$ be orthonormal slow and fast
eigenvectors of $G$. In oriented difference coordinates $(a,h)$
for readouts and all hidden variables, the derivative of each
permitted analytic mask extension is
\[
           a'=(I-G)a+\eta K_M^\top h,\qquad h'=h+\eta K_M a.
\]
Here $K_M$ has oriented half-gradient columns in their own
hidden blocks, and $\bar K$ has columns $w_j^0$ from §3.
Put $u=\bar K v$, $W=u/\|u\|^2$. The length of $u$ is bounded
above and away from zero. By orthogonality in each block,
$K_M v=u+e_M$ with $u\perp e_M$, $\|e_M\|\le\rho\|u\|$
for a fixed $\rho<2$. Thus
\[
 W^\top K_M v=1,\qquad
     (h^\top K_M v)(W^\top h)\ge -\rho^2\|h\|^2/4
\]
by completing a square.

Write $a=xv+yf$ and use a fixed large $J>0$ in
\[
              I_*=\|h\|^2-\|a\|^2+J\eta x W^\top h.
\]
The increment of the first two terms equals
\[
  \sigma(2-\sigma)x^2+\theta(2-\theta)y^2+
   2\eta(Ga)\cdot K_M^\top h+
          \eta^2(\|K_M a\|^2-\|K_M^\top h\|^2).
\]
By Young's inequality this is at least
$k(\sigma x^2+y^2)-C_0\eta^2\|h\|^2$, uniformly down to
$\sigma=0$. The increment of the cross term equals
\[
 \begin{split}
   &-J\eta\sigma x W^\top h+
    J\eta^2\big[(h^\top K_M v)(W^\top h)
      +(1-\sigma)x(x+y W^\top K_M f)\big]\\
   &\hspace{35mm}+ J\eta^3(h^\top K_M v)(W^\top K_M a).
 \end{split}
\]
The first term is absorbed by half the $\sigma x^2$ allowance
and $O_J(\sigma\eta^2)\|h\|^2$. The mixed $xy$ term costs
at most half the $y^2$ allowance plus $O_J(\eta^4)x^2$.
Since $\sigma\le K\eta$, we obtain
\[
 \Delta I_*\ge k y^2+
  \eta^2[J x^2-(C_0+J\rho^2/4)\|h\|^2]
               -O_J(\eta^3)(\|a\|^2+\|h\|^2).
\]
Choose $J$ large, then $C_0+J\rho^2/4<D_0<J$. The form
$\Delta I_*+D_0\eta^2 I_*$ has strict slack of order $\eta^2$
on unit vectors. It remains nonnegative under matrix errors
of norm at most $\eta^3$ at small step.

As in [the hidden-slice lemma](HIDDEN-SLICE-VOLUME.md),
use a convex ball where every permitted analytic derivative is
that close to its value at the reference endpoint. Integrate
the chosen extension on joining segments. The same form $I_*$
works throughout the ball on a common word. On a slice with
both initial readouts fixed the initial value is $\|h\|^2$,
and $I_*\le(1+O_J(\eta^2))\|h\|^2$ by completing the square.
The terminal hidden map on an $n$-step word has inverse
Lipschitz constant at most $2(1-D_0\eta^2)^{-n/2}$ there.
This proves the claimed cost on the six-dimensional slice.

## 7. Localization and conclusion

A fixed row gives a balance equation $w_j^0\cdot u_{j,*}=0$.
The changing row gives that equation and $e_1\cdot u_{1,*}=0$,
independent by orthogonality. The terminal hidden subspace
therefore has codimension $2+b$ for $b=0,1$ changing rows.
Take the exponent $d$ from (5) for the matrix used in the
applicable count. Choose a rational upper ratio
$r_*=1-d+O(\eta^2)<1$ strictly above the late ratios of $A$.
Summing future increments gives hidden tube widths $O(r_*^n)$.
With $\xi$ fixed in $(0,1/2)$, the upper logarithmic volume
rate on the slice is at most
\[
     b(2+\xi)d+(2+b)\log r_*-3\log(1-D_0\eta^2)<0
\]
since $d\ge k\eta$. For two fixed masks or an eventually
periodic word the count rate is zero.

Use countably many rational balls contained in the derivative
neighborhoods, with a single reference form per ball and mask
class. Specify signs, masks and tie sets, integer starts and
tube constants, rational ratios, finite initial prefixes and
the applicable word data as in
[the physical count and volume argument](COUPLED-RATIONAL-RETURNS.md#4-hidden-volume-conclusion).
These data include integer duration bounds and finite phase
lists, rational group weights or the dyadic alignment and
finite block list. Each count bounds the whole localized
list. Its strict volume inequality can be checked against any
trajectory supplying those choices. No localization by an
individual real endpoint, overlap or phase is needed. One can
take Borel supersets using the ball, word and tube tests.
Fubini and finite-time absolute continuity, also after projection
away from frozen units, give nullity. Together with §2 this
proves (1)'s assertion. Convergence and fixed spectral cutoffs
are hypotheses throughout.

## Finite replay

Run `python -B verify_o8_finite_fast_curvature.py` with
SymPy and mpmath. It checks the central coefficient and slow
slice defects in 54 examples exactly and tests the dyadic
bounds at 384 doubled levels across 24 spectral examples in
high precision. The examples test the calculations independently
of trajectory realization. The uniform estimates and nullity
use the proof above.

## Combined positive-overlap result

For any fixed $0<\delta<1/4$, at sufficiently small fixed steps,
the strict verdict on convergent pairs with $Q_{12}>0$,
$\theta\le2-\delta$ and $|\theta+\sigma-2|\ge\delta$ is
almost surely eventually constant throughout the three stated
data ranges. The event is null at lengths four and six.
At length five the verdict is positivity of the frozen offset.

Indeed use [comparable scales](COMPARABLE-PAIR-SCALES.md)
when $\sigma\ge\theta/4$. Otherwise fix a sufficiently large
$K$ from [separated scales, §7](SEPARATED-PAIR-SCALES.md#7-from-small-curvature-to-the-full-stable-range)
for this $\delta$, which covers $\sigma\ge K\eta$.
For $\sigma\le K\eta$ choose the positive curvature cutoff
from [the nearly singular case](NEARLY-SINGULAR-PAIR.md)
for that $K$, then use the theorem here above that cutoff.
Take the least of the resulting finite collection of step
bounds. This argument does not send $\delta$ to zero at a
fixed step. The full Gaussian probability limit remains open.
