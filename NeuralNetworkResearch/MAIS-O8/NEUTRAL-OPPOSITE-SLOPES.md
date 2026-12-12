# O8 — neutral opposite slopes on the persistent ray

We resolve the neutral equalities for $2<\alpha<4$ in
[the persistent-ray argument, §5.3](SINGLE-TIE-AND-PERSISTENT-RAY.md).
Here $\alpha=(4-3\varepsilon)/\varepsilon$, the hidden limit is
$u_*=\rho(16,-1,-4)$ with $\rho>0$, and the gate of $X=(1,0,4)$
is permanently on. The remaining gate is $Y=(1,4,3)$. Work on a
converging, strictly alternating, one-live tail. Fix the data and
a sufficiently small fixed step as in the
[alternation theorem](ALTERNATION-AND-NULL-FAST-LIMITS.md), with
$\eta\le1/(512 B^3)$. Discard finite-time ties and zero readouts,
null under absolutely continuous initialization. Conclusions about
a null basin are measure statements. Throughout the pair
analysis use $b=-a$, $z=Y\cdot u$, $w=u-u_*$, and $H_b=-H$.
This makes the remaining tied label positive in the oriented dynamics.
The two gradients at zero logits, for $z<0,z>0$ respectively, are
\[
 k_0=s(-1-\alpha,12,-7-4\alpha),\qquad k_1=k_0+sY,\qquad
 s=\varepsilon/32 .
\]
Put $c_i=\eta^2\|k_i\|^2$, $\lambda_i=c_i-2\kappa$ and
$\kappa=2-Q_\infty>0$. Assume $\min_i\lambda_i=0$.
Both $Y\cdot k_0=s(26-13\alpha)<0$ and
$Y\cdot k_1=s(52-13\alpha)>0$ are strict. The two gradients are
independent and have positive inner product.

## 1. Volume if the squared norms differ

Pair a positive $b=A$ and the following $b'=-C$, and write $d=A-C$,
$x=d/A$. The plus subscript denotes the next positive start.
By the [pair identities](LENGTH-FOUR-NEAR-CRITICAL.md), all successive
amplitude ratios are bounded and bounded away from zero on a late
tail. The positive step is repelling at the tie so both steps have
the same mask $i$. We have
\[
 A_+=(1+\lambda_i)A+\kappa d+o(A),\quad
 d_+=(1+\kappa^2+c')d+\kappa\lambda_i A+o(A),              \tag{1}
\]
where $c'=\eta^2\bar k\cdot k_i$ and $\bar k$ averages the two
possible gradients on the straight segment between pair starts.
In particular $c'$ is bounded below by a strictly positive constant.

Assume the side changes infinitely often, since otherwise the
fixed-mask null theorem applies. We have $\limsup x\le0$. In fact
a sufficiently late $x\ge\delta>0$ keeps the side fixed, by
$z_+-z=\eta (Y\cdot k_i)d+O(A^2)$. On that side
\[
 d_+-x A_+=\kappa[(2+\kappa)x-x^2+\lambda_i]A+o(A).
\]
Thus the ratio increases by at least a fixed amount, perpetually,
contradicting $x<1$.

Choose $\theta$ with
$\kappa/(\kappa^2+\min c')\le\theta<1/\kappa$, using the uniform
lower bound for $c'$. Put $W=A-\theta d$, comparable with $A$ on
a late tail since $\limsup x\le0$ and $x$ is bounded. By (1),
\[
 W_+-W=(1-\theta\kappa)\lambda_i A+
       [\kappa-\theta(\kappa^2+c')]d+o(A).
\]
Thus $\liminf W_+/W\ge1$ with a strict gap on pairs using a
positive $\lambda_i$. Since $W\to0$, summing the log ratios shows
that those pairs have zero upper density. If $\alpha\ne3$ the
norms differ, so exactly one pair type has zero upper density.
The absolute Jacobian determinant at either mask center equals
$1-\kappa+c_i\ge1+\kappa$. Both analytic extensions are locally
injective and volume-expanding. The entropy argument in
[the neutral case of the length-four proof](LENGTH-FOUR-NEAR-CRITICAL.md)
therefore makes this basin null. Explicitly, in a small ball with
per-step volume expansion at least $\beta>1$, words with a fraction
at most $\delta$ of the rarer pair have count at most
$\exp(n[-\delta\log\delta-(1-\delta)\log(1-\delta)])$ in $n$
pairs. Take $\delta$ small enough that the base is below $\beta^2$
and use a countable cover and tail times.

## 2. Equal norms at $\alpha=3$

Both $\lambda_i=0$. Here $x\to0$: in addition to the upper bound
just proved, a late $x\le-\delta<0$ would give
$d_+\le(1+c_*)d$ for some $c_*>0$ and $A_+\le A$ by (1).
This would persist despite $d\to0$. Hence $C/A\to1$,
$A_+/A\to1$.

Write $Q=Q_\infty$, $V=\frac14\sum_j\omega_j[u_*\cdot x_j]_+x_j$,
and $T$ for the sum of the squared readout magnitudes from the
current start to infinity, including that start. The
[endpoint theorem](REVERSAL-ENDPOINTS.md) gives $T<\infty$.
Here $V=(\rho\varepsilon/64)(72,124,114)$ by the strict active set.
On mask $i$, the expansions in the oriented scalar are
\[
 \begin{split}
 u'&=u+\eta A k_i-\eta A^2(V+o(1)),\\
 u_+&=u+\eta k_i d-\eta(A^2+C^2)(V+o(1)),\\
 Q(u,b)&=Q+2\eta V\cdot w+O(\|w\|^2+A^2),\\
 u_*\cdot w&=(Q+o(1))T .                                  \tag{2}
 \end{split}
\]
Here $Q(u,b)$ is the exact mean-value coefficient defined by
$b'= (1-Q(u,b))b+\eta H_b(u)$. The expansion follows from the
sigmoid's zero second derivative at zero, and the last line by
summing the hidden updates against $u_*$ since every $u_*\cdot k_i=0$.
In particular the common mean-value coefficient is unaffected by
reversing both labels and readout.

### 2.1. Resolving the sign of $d$ on the active side

Put $R=A+\|w\|$ and $U=A R$. As $d=o(A)$, (2) gives
$\|w_+-w\|=o(A)$ and $U_+/U\to1$. From the two scalar steps,
\[
 \begin{split}
 A_+-A&=\kappa d+4\eta A\,V\cdot w+\eta^2 A^2 k_i\cdot V+o(U),\\
 d_+&=(1+\kappa^2+c')d+G+o(U),\\
 G&=4\kappa\eta A\, V\cdot w+
             \eta^2 A^2(\kappa k_i-2\bar k)\cdot V .          \tag{3}
 \end{split}
\]
For the first identity use
$A_+=(Q(u',-C)-1)C+\eta H_b(u')$,
$\eta H_b(u)=d-(2-Q(u,A))A$ and
$\eta(H_b(u')-H_b(u))=c_i A-\eta^2 A^2 k_i\cdot V+o(A^2)$.
In the product of the coefficient change with $C$ one may replace
$C$ by $A$ at cost $o(U)$. The middle coefficient has the extra
term $2\eta^2 A V\cdot k_i$ compared to the starting expansion.
For the second identity subtract the two start equations for $d$
and $d_+$. The change of their $Q$ coefficients is
$O(\|w_+-w\|+R^2)=o(R)$, and $A_+-A=o(A)$. Finally
$\eta(H_b(u_+)-H_b(u))=c'd-2\eta^2 A^2\bar k\cdot V+o(U)$.

In (3) the multiplier of $d$ is bounded below by a fixed $b_*>1$
and $|G|\le C_* U$. Iterating backwards from the future gives
$|d|=O(U)$. Indeed take $1<b'<b_*$ and restrict to a tail on
which $U_+\le b' U$. The geometric sum has ratio at most $b'/b_*$
and the terminal term tends to zero since $d$ is bounded.

On side one, $z>0$, we claim $V\cdot w\ge c R$ for a fixed $c>0$
on a tail. To see this, put
$l_i=k_i-\|k_i\|^2Y/(Y\cdot k_i)$. Up to the common factors
$s$ and $\rho\varepsilon/64$, the inner products are
\[
 k_0\cdot V=-966,\quad k_1\cdot V=-56,\qquad
 l_0\cdot V=35504,\quad l_1\cdot V=-36526.
\]
In the orthogonal basis $k_1,l_1,u_*$ we have
$k_1\cdot w=H_b(u)=-(\kappa/\eta+o(1))A$ and
$l_1\cdot w\le k_1\cdot w$ since $Y\cdot k_1>0$ and $z>0$.
Also $u_*\cdot w>0$ eventually. All three coordinates thus
contribute with the same positive sign to $V\cdot w$, giving
a lower bound by a positive constant times $\|w\|+A$.

It follows that $d<0$ at every sufficiently late side-one start.
Here it matters that the future need not stay on side one.
For any fixed number of subsequent pairs, $A$ and $R$ have ratios
to their starting values tending to one and the total displacement
is $o(A)$. Thus $V\cdot w\ge cR/2$ persists for that fixed number
of pairs independently of the intervening sides. Moreover
$(\kappa k_i-2\bar k)\cdot V>0$ on either side, since
$112-966\kappa>0$ by $\kappa=\eta^2 s^2 521/2$ and the step bounds.
Hence $G+o(U)\ge c'_* U$ for a fixed $c'_* >0$ for each of these
pairs. If $d\ge0$ at arbitrarily late active starts, run (3)
forward for a fixed number of pairs so large that the geometric
lower bound from this positive forcing exceeds the uniform bound
$|d|/U=O(1)$. This is possible since $b_*>1$ and $U$ stays
within a factor of two of its initial value on any such fixed
number of pairs sufficiently late. The contradiction proves the sign.

### 2.2. The final projection

We have $l_0\cdot k_0=0$, $l_0\cdot k_1>0$ and $l_0\cdot V>0$.
Thus (2) and the preceding sign show that $l_0\cdot w$ strictly
decreases at every pair on a late tail. Its limit is zero, so
$l_0\cdot w>0$. But on side zero
$H_b(u)=l_0\cdot w+\|k_0\|^2 z/(Y\cdot k_0)>0$, contradicting
$H_b(u)=-(\kappa/\eta+o(1))A$. This excludes recurrent changes.
The fixed-mask case is null as before.

Together the arguments remove the neutral equalities for both
strictly opposing slopes. They do not use a density for $Q_\infty$
and do not discard a prescribed scalar curvature as a null event
without proof.
