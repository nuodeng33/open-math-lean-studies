# O8 — affine cone tests for two fixed activation masks

Use the hypotheses of [reciprocal heights](RECIPROCAL-HEIGHTS.md).
There are two surviving rows, both readouts change sign
infinitely often, neither is ever zero and their training
masks are fixed on a tail. Take $L\ge4$, positive diversity
and a sufficiently small fixed step. The input vectors are
$x_i=(1,p_i,c_i)$ and the labels are $y_i=\operatorname{sgn}(c_i-p_i)$.
Use the activation $z_{hi}=[u_h\cdot x_i]_+$, margin
$m_i=y_i\sum_h a_h z_{hi}$ and
$\beta_i=\omega_i/(1+\exp m_i)$. Every $\omega_i>0$,
their sum is one and $\omega_*=\min_i\omega_i$.
Write $I_h$ for the mask of row $h$, $R_h$ for the
residual mass on $I_h$ and $R$ for that on the active union.
Each $I_h$ contains both labels, since otherwise the
readout is monotone on the fixed-mask tail.

The following tests use just the two sets of active grid
points. They require no comparison of the activation
maxima. They test the two affine rows **simultaneously**
and use the signs of the margins at the active points of
one of them. At length four, of the $133^2=17689$ ordered
pairs of mixed masks, 7,228 pass in at least one direction.
The other 10,461 pairs force convergence if the stated
tail conditions hold. The tests are necessary for the
remaining divergent alternative. Passing them gives no
construction of that alternative.

## 1. The tests

Order the two masks as $A=I_j,B=I_l$, and choose a sign
$s$ for row $j$. Let
\[
 S=A\cap B,\quad E=B\setminus A,\quad
 W=\{i\in A:y_i=-s\},\qquad D=\{i\in E:y_i=s\}.
\]
Thus $D$ consists of the exclusive wrong inputs of row $l$
when its sign is $-s$. Require
\[
                         W\subseteq B,\qquad E\ne\varnothing.   \tag{1}
\]

For two affine functions on the grid, written
$U_i=U\cdot x_i$ and $V_i=V\cdot x_i$ with $U,V\in\mathbb R^3$,
define the strict constraints as follows.

* $U_i>0$ on $A$ and $U_i<0$ outside $A$.
* $V_i>0$ on $B$ and $V_i<0$ outside $B$.
* On $A$ require $M_i>0$, where
  \[
    M_i=s y_i\big(U_i-\mathbf1_{\{i\in B\}}V_i\big).
  \]

Require simultaneous feasibility of these strict constraints.
Write $\mathcal K$ for their **weak** form, with equality
allowed. The additional tests are the following.

1. If $D\ne\varnothing$, require a member of $\mathcal K$
   with
   \[
                   V_i=0\ (i\in D),\qquad \max_{i\in W}V_i>0.   \tag{2}
   \]
2. If $D=\varnothing$, require some $e\in E$ for which
   **both** conditions below hold. The two witnesses
   can be different.
   * A member of $\mathcal K$ has
     \[
                        V_e=0,\qquad \max_{i\in S}V_i>0.         \tag{3}
     \]
   * A strict witness can be chosen with
     \[
                  V_i\ge V_e\ (i\in E),\qquad
                         M_i>V_e\ (i\in A).                    \tag{4}
     \]

For example (2) already fails when every vector $x_i$
for $i\in W$ lies in the sum of the linear span of the
$x_k$ for $k\in D$ and the nonnegative cone of those
outside $B$. Indeed its value under $V$ is then nonpositive.
This includes the case where $D$ spans the entire space.
The simultaneous constraints can be used even when the
bound by that simple span and cone does not apply.

**Theorem.** Reset on a fixed-mask tail. For each fixed
$\epsilon>0$ and sufficiently small fixed step depending
on the data and $\epsilon$, on every finite horizon $[0,n)$
the pairs $(j,k)$ for which the tests fail at
$(I_j,I_{3-j},\operatorname{sgn}a_{j,k})$ have total
weight at most $C_{\rm init}+\epsilon D_2(n)$, where
\[
                f_{j,k}=|a_{j,k}|R_{j,k},\qquad
                D_2(n)=\sum_{k<n,j} f_{j,k}^2 .
\]
The initial constant is independent of $n$. In particular
if neither ordering of the masks with either sign passes,
take $\epsilon=1/2$. Then $D_2$ stays bounded, so the
parameters converge to a balanced finite zero-readout
endpoint by [residual persistence, §4](RESIDUAL-PERSISTENCE.md#4-what-a-nonconvergent-reversing-pair-would-require).
At the steps of the [fixed-mask basin exclusion](ZERO-DIVERSITY-FINITE-DECISION.md#52-any-finite-limit-with-an-eventual-nonempty-fixed-mask-has-a-null-basin)
this excludes such a tail almost surely under the original
absolutely continuous law, allowing the countably many
reset times and mask prefixes.

## 2. A point with small strong residual and small partner derivative

Apply the [residual-time partition](RECIPROCAL-HEIGHTS.md#2-a-residual-time-partition)
with the extra term $\sum_{t\in J}\|g_t\|^2$ in each
block cost $B_J$, where $g_t=(a_{t+1}-a_t)/\eta$.
Its bound on $\sum_J B_J$ still holds since
$\sum_t\|g_t\|^2\le C_{\rm init}+(2L+1)^2 D_2(n)$
by the imbalance identity. This also permits the same
discard argument after changing the two small thresholds.
Horizons of insufficient clock duration have bounded
$D_2(n)$ as in that proof. Work on a remaining pair
$(j,k)$ in a block $J$. Put
\[
 a=|a_{j,k}|,\quad r=R_{j,k},\quad f=ar,\quad
 H=\max_{i\in W}z_{ji,k},\qquad
 Z=\max_{i\in S}z_{li,k}.
\]
For now allow zero if $S$ is empty. Constants denoted by
$c,C$ can change below and depend on the data and
$\epsilon$, uniformly in horizon and small step.

The clock lengths $p_t$ of the [fixed-mask proof](FIXED-MASK-RESIDUAL-TIME.md#1-exact-change-of-loss-and-clock)
satisfy $R_t\le p_t\le K R_t$ for fixed $K$, and
$0<p_t\le1$. Write $P_J=\sum_{t\in J}p_t$.
From the cited estimates,
\[
 \begin{split}
    c/\eta\le P_J\le C/\eta,\quad
    \sum_{t\in J}R_{j,t}\le Cr,\quad
    \sum_{t\in J}R_{l,t}\ge c/\eta,\quad B_J\le C f^2,\\
    H\ge c a,\qquad
    \max_{i,h,\,t\in J}|z_{hi,t}-z_{hi,k}|\le C\eta f .          \tag{5}
 \end{split}
\]
The maximum here ranges over every input $i$, both rows
$h$ and all $t\in J$. The wrong-height bound on row $j$
uses its next reversal, which need not be on the horizon.
In particular $E$ is nonempty by the two residual sums.

Call a time $t\in J$ typical if
\[
 \begin{split}
   R_{j,t}\le C\eta r p_t,\qquad
   |a_{j,t}-a_{j,k}|\le C\sqrt{\eta r}\,a,\qquad
   |a_{l,t}|\le C\eta f,\qquad
   \|g_t\|\le C\sqrt{\eta p_t}\, f .                           \tag{6}
 \end{split}
\]
These times have at least $9/10$ of the $p$ mass for
large enough fixed constants. The first three bounds
follow from [the sampling calculation](RECIPROCAL-HEIGHTS.md#3-observing-the-other-row-in-the-same-block)
with smaller failure probabilities. For the last, the
mean of $\|g_t\|^2/p_t$ under $p_t/P_J$ is at most
$C\eta f^2$ by the enlarged budget.

Fix such a $t$. Then $a_{j,t}$ has sign $s$ and magnitude
$u\in[a/2,2a]$. The margins on $A$ satisfy
\[
                m_{i,t}\ge \log\frac{c}{\eta r p_t}
                             \ge \tfrac12\log\frac1{\eta r} .   \tag{7}
\]
This implies $W\subseteq B$ and the partner has sign $-s$.
Write $v=|a_{l,t}|$ and set $U=u\,u_{j,t}$, $V=v\,u_{l,t}$.
Then $m_{i,t}=M_i$ on $A$. Inactive gates could be zero.
Decreasing both intercepts by the same sufficiently small
amount makes them strictly negative and preserves all
positive signs and strict margin gaps. This proves the
strict test and allows strict inactive signs also in (4).
For the next estimates keep the original intercepts.
By (5) and (7),
\[
          v\max_{i\in W} z_{li,t}
                 \ge c\left(a H+\log\frac1{\eta r}\right).     \tag{8}
\]
In particular $Z\ge c H/(\eta r)$, since $v\le C\eta f$
and the height changes are $O(\eta f)$. Thus $S$ contains
a large partner height, independently of any larger
maximum outside $A$.

## 3. A vanishing exclusive height relative to the shared heights

Suppose first that $D$ is nonempty. Every $i\in D$ has
negative margin $-v z_{li,t}$, so $\beta_{i,t}\ge\omega_*/2$.
For each weak-correct input ($y_i=-s$) active on $l$,
\[
             v z_{li,t}=m_{i,t}+u z_{ji,t}.
\]
Pair the partner derivative with its own sign and
multiply by $v$. The sum over $D$ is bounded by the
whole positive contribution plus $v|g_{l,t}|$. Hence
\[
  \frac{\omega_*}{2}\max_{i\in D}V_i
    \le 1/e_{\rm nat}+u(H+C\eta f)R_{j,t}+v|g_{l,t}|
    \le C(1+\eta r a H),                                     \tag{9}
\]
where $e_{\rm nat}=\exp(1)$. The first bound uses
$\sum_i\beta_i[m_i]_+\le1/e_{\rm nat}$. For the second
use (6), $f=ar$, $r\le1$ and $H\ge ca$.
By (8) this means
\[
              \max_D V_i/\max_W V_i
                    \le C\left(\eta+1/\log(1/\eta)\right).
\]
If (2) is infeasible this ratio has a strictly positive
lower bound on $\mathcal K$ wherever the denominator is
positive. For a direct proof, $\mathcal K$ is a pointed
polyhedral cone because all evaluations of each affine
row have prescribed weak signs and the inputs span the
space. It is generated by finitely many extreme rays.
Indeed the sum of the sign-adjusted evaluations of the
two rows is strictly positive off zero and cuts out a
compact polytope at value one. Successively splitting
along lines in its faces until at vertices proves the
generation assertion. On each ray the sum over $D$
then bounds a fixed positive multiple of the sum over
$W$, by infeasibility. Add these inequalities and compare
sums with maxima. This avoids any compactness assumption
on $U,V$ divided by $\max_W V_i$. There are finitely
many choices of the two masks and $s$, so sufficiently
small step forces (2) in all cases of interest.

Suppose instead $D$ is empty. The nonempty $E$ consists
entirely of label $-s$. Choose $e\in E$ of smallest
$z_{li,t}$. In (6) the residual mass of $E$ is at
least $p_t/(2K)$, since it equals $R_t-R_{j,t}$.
A member of $E$ thus has residual at least $c p_t$,
so the minimum margin $V_e$ on $E$ is at most
$\log(1/(c p_t))$. Together with the **first** lower
bound in (7), this gives (4) for the same $e$.

Choose typical times $b,d$ near the beginning and
end of $J$ so the clock length of $[b,d)$ is at least
$P_J/3$. This follows by the $9/10$ bound and mesh at
most one for large $P_J$. Since the $E$ labels are
identical, telescoping $a_l$ between these two times
gives
\[
 \sum_{b\le t'<d}\sum_{i\in E}\beta_{i,t'}z_{li,t'}
       \le \frac{|a_{l,d}-a_{l,b}|}{\eta}
                   +\sum_{b\le t'<d}\sum_{i\in S}\beta_{i,t'}z_{li,t'}
       \le C f+Cr(Z+C\eta f).
\]
No control of the intermediate signs is needed.
Over these steps the total $E$ residual is at least
$c/\eta$, using (5) and $R\ge p/K$. At every such
step each $E$ height is at least $z_{le,t}-C\eta f$
by (5), changing $C$ for the difference of two times.
Consequently
\[
           z_{le,t}\le C\eta(f+rZ)\le C'\eta r Z ,
\]
where $a\le C H\le C\eta r Z$. The largest $S$ height
at $t$ is at least $Z/2$. Thus $V_e/\max_{i\in S}V_i$
tends uniformly to zero. The same polyhedral argument,
with this single $e$ and $S$ instead of $D,W$, forces
(3). This proves the theorem.

## 4. Exact enumeration for length four

The [replay](verify_o8_fixed_mask_cones.py) uses only
integer arithmetic and Python's standard library. Run
`python -B verify_o8_fixed_mask_cones.py` with assertions.
Here are the counts after successive filters.

| Conditions through this stage | Ordered test triples $(A,B,s)$ | Ordered mask pairs with some test direction |
|---|---:|---:|
| (1), both masks mixed | 11,339 | 13,858 |
| Strict simultaneous signs | 7,928 | 11,490 |
| (2) when $D$ is nonempty | 5,617 | 7,790 |
| (3) for some $e$ when $D$ is empty | 4,959 | 7,274 |
| Also (4) for the same $e$ | 4,830 | 7,228 |

The ordered mask-pair column counts a pair once if
either ordering with either sign passes. Thus the two
columns count different sets. Equal masks fail (1).
These numbers are for the tests only, with no assertion
that the remaining pairs support an actual orbit.

Here are details of completeness of the calculation.

* The grid has sixteen inputs. A nonempty strict mask is
  a set cut off by a threshold in some ordering by a linear
  form on $(p,c)$. The ordering can be chosen without ties by
  a small perturbation. It changes only at directions
  perpendicular to pairwise differences. The code tests
  both sides of every such wall in both orientations.
  A perturbation by a perpendicular vector divided by 64
  changes each nonzero integer comparison by less than one,
  since the squared lengths of grid differences are at
  most 25. Equal comparisons on a wall become strict.
  All thresholds are tested. Keeping both labels gives
  133 masks.
* In six dimensions the only linear forms in the weak
  constraints are evaluations of $U,V,U-V$ at grid points,
  up to sign. On an extreme ray at least five independent
  equalities hold. If one of the three vectors is zero,
  the remaining direction is determined by two independent
  grid equalities. If none is zero, each vector has at
  most two independent evaluation equalities. Two of
  the three vectors must therefore each have two and
  the third has at least one. Generate the two directions
  by cross products. One equality on the third vector
  must give a nontrivial relation between their two
  scales, or the ray would have dimension at least two.
  Both coefficients in that relation must be nonzero
  since both vectors are nonzero. The code tries all
  three choices of the two vectors, all directions and
  all remaining grid equalities. This gives 99,903
  candidate lines before filtering, using both signs.
* Filter directions by the weak conditions, requiring
  zero evaluations as indicated in (2) or (3). The
  latter zero tests cut out faces, since the selected
  evaluations are nonnegative. Any strict condition
  feasible on the cone has a positive witness on one
  of its rays. Conversely for simultaneous strictness
  one can sum the witnesses for the individual strict
  inequalities since the others hold weakly on each
  of them.
* For (4) the extra cross-input comparisons require a
  separate test. Scale the finitely many homogeneous
  strict inequalities to have right side one, keeping
  right side zero on weak inequalities. The routine
  `lp` starts at zero and processes one half-space at
  a time. If the current feasible point fails the new
  test, the enlarged system is feasible precisely when
  the earlier constraints have a solution on the new
  boundary. Indeed a segment from the current point
  to any new solution crosses it. Eliminate a variable
  by that equality, solve recursively and restore it
  by substitution. A violated constant inequality
  fails immediately. Positive common denominators
  suffice throughout. The code also rechecks the
  returned witness against the complete list.

For concrete exclusions, index points from zero in
order of increasing $p$, then increasing $c$, skipping
the diagonal. Let bit $i$ mark input $i$. The pairs
$(\mathtt{81},\mathtt{493})$, $(\mathtt{1ff},\mathtt{ed91})$
and $(\mathtt{dff},\mathtt{2dbf})$ in hexadecimal pass
through the second, third and fourth stages respectively,
and fail the next stage in every direction. In particular
the last two exclusions involve a partner for which
**none** of the exclusive inputs is wrong in the tested
orientation. They do not follow simply by requiring
collinearity of the exclusive wrong inputs.

The finite calculation tests linear constraints. It
does not estimate the step cutoff by simulation or
verify the asymptotic residual-time inequalities.
