# O8 — angular limits for interacting bounded survivors

Use the original simultaneous iteration with fixed $L\ge4$,
$0<\varepsilon\le1$ and finite width. Fix a joint radius bound $R$
for the surviving parameters on a tail. Frozen units can be removed
from training. Take steps sufficiently small depending on the fixed
data and $R$, as in [the bounded convergence theorem](MULTI-LIVE-BOUNDED-CONVERGENCE.md).
Work on a nonstationary tail without further training deaths.
We use that theorem's notation $G$ for improvement over loss $\log2$
and $M$ for the norm of the pair of readouts and readout gradients.
The hidden limits $u_{j,*}$ are balanced and all readouts tend to
zero. Let $s$ be the number of remaining units, put
$z_{ji}=[u_{j,*}\cdot x_i]_+$ and define the symmetric matrix
\[
                     C_{jl}=\tfrac14\sum_i\omega_i z_{ji}z_{li}.
\]
The factor $\eta$ is **not** included in $C$.

**Consequence for two units.** For each fixed $\nu>0$, at
sufficiently small fixed steps depending also on $\nu$, every
such two-survivor path with $C_{12}\ge\nu$ has both strict
readout signs eventually constant. Both readouts are then bounded
away from zero **relative to the total displacement from the
limit**, by a constant independent of the path and step. This
does not give an absolute lower bound on the readouts.

We first prove a compactness assertion with no overlap or sign
assumption, for any number of survivors.

## 1. A uniform negative level on the sphere

Write $b=(a,v)$ with $v_j=u_j-u_{j,*}$, and $r=\|b\|$.
On a late tail there are constants independent of sufficiently
small steps and paths such that
\[
                  c r^2\le -G\le C_0 r^2.                  \tag{1}
\]
Indeed write $E=-G$. The earlier block estimate has fixed $T,c_1$
and gives $E_k-E_{k+T}\ge c_1\eta T M_k^2$ and
$0\le E_k\le M_k^2/2$ on the tail. Also
$\|\Delta b_k\|\le B\eta M_k$ and $M$ is Lipschitz on the ball.
Hence $M_{k+i}\ge(1-C_2\eta)^i M_k$ for a fixed $C_2$.
Sum the block inequality over $\lfloor1/(\eta T)\rfloor$ blocks
to get $E_k\ge c_3 M_k^2$ uniformly, reducing the step range so
there are at least $1/(2\eta T)$ such blocks.
Since $E_{k+T}\le(1-2c_1\eta T)E_k$ and
$M_{k+i}\le(1+C_2\eta)^i M_k$ within each block,
\[
           r_k\le\sum_{i\ge k}B\eta M_i\le C_3\sqrt{E_k}.
\]
The reverse bound follows from $E_k\le M_k^2/2$ and the Lipschitz
bound with $M=0$ at the limit.

Fix the limiting strict-active and tie sets $J_j,T_j$ of each
unit. Terms of strict sign can be treated with their exact final
signs after an individual tail reset. Define the continuous,
piecewise quadratic homogeneous function
\[
 F(a,v)=-\tfrac12 a^\top C a+\sum_j a_j H_j(v_j),\quad
 H_j(y)=\tfrac12\sum_{i\in J_j}\omega_i y_i^{\rm lab} (x_i\cdot y)
       +\tfrac12\sum_{i\in T_j}\omega_i y_i^{\rm lab} [x_i\cdot y]_+ ,
\]
where $y_i^{\rm lab}$ denotes the training label. Then
\[
 G=F(b)+O(r^3),\qquad b'=b+\eta(D_M b+O(r^2)).
\]
Here $M$ as a subscript labels a current mask, and $D_M$ is the
symmetric Hessian of the corresponding quadratic piece of $F$.
The expansions follow by the scalar sigmoid derivative and balance.
The first-order corrector for the readouts is $-C a$. The hidden
derivative term is the readout times the corresponding half-gradient.
Remainder bounds can be taken common on the ball once the strict
signs are correct. In particular $F(b/r)\le-c/2$ eventually.
The normalized state $x=b/r$ obeys
\[
 x'=x+\eta(I-xx^\top)D_M x+O(\eta^2+\eta r).              \tag{2}
\]
All masks give the same quadratic value at a tie. We allow
either adjoining status for each gate in the limiting argument,
without changing the actual derivative-zero convention.

## 2. Vanishing-step limits of the angular tails

Take any sequence of such paths with steps decreasing to zero.
Pass to a subsequence with fixed survivor count and limiting gate
classes $J_j,T_j$ and convergent matrices $C$. The limiting
quadratic is defined using these classes even if new equalities
would occur at the limit of the endpoints. For each path form
the compact set of accumulation points of $x$ at late times.
Pass to a further subsequence where these sets converge in
Hausdorff distance on the sphere, with limit $K$. Then $K$ is
nonempty, connected and contained in a single negative level of
$F$. Moreover for every $x\in K$,
\[
                   0\in(I-xx^\top)\operatorname{co}
                         \{D_M x:M\text{ compatible at }x\}.
                                                               \tag{3}
\]
The convex hull uses only masks agreeing with all nonzero signs.
It is harmless here to allow even masks which are not approached.

To prove this, take any converging sequence of angular points on
these paths after arbitrarily late resets with $r$ uniformly tending
to zero along the tails. Interpolate with time spacing $\eta$.
On a fixed time interval (2) gives uniform bounded speeds.
Subsequential uniform limits $x(t)$ are absolutely continuous and
satisfy the corresponding differential inclusion from (3), with
$\dot x$ on the left. Indeed take uniform limits of the primitives
of the finitely many mask indicators. Their derivatives are
nonnegative and sum to one almost everywhere. A strict sign holds
on an open interval and rules out every inconsistent mask there.
Integrating (2) and using uniform convergence on each fixed
interval proves the inclusion. The argument also allows backward
windows by starting later than the chosen window length.

At almost every time the derivative of any tying linear form
vanishes on its zero set. Thus all compatible gradients have the
same product with $\dot x$ there. Taking the convex combination
and using $x\cdot\dot x=0$ gives the exact identity
\[
                      \frac{d}{dt}F(x(t))=\|\dot x(t)\|^2.   \tag{4}
\]
This uses the elementary chain rule on the finitely many ReLU
terms, including their zero sets.

The critical values in (3) are finite. For each possible tie
pattern let $V$ be the subspace cut out by its tying equations.
Orthogonally project onto $V$. All projected gradients at $x$
agree, since mask differences are normal to $V$. Condition
(3) implies that $x$ is an eigenvector of the symmetric
compression of one $D_M$ to $V$, with eigenvalue $2F(x)$.
There are only finitely many such compressions.

If $K$ met two distinct levels, choose a noncritical level $e$
strictly between them. For each sufficiently late member of the
subsequence its angular path visits levels strictly above and
strictly below $e$ infinitely often, with a common positive margin.
Use the fixed limiting $F$ to measure levels. Take a late downward
passage and the last point at or above $e$ before reaching the
lower margin. The starting value differs from $e$ by $O(\eta)$,
and a fixed positive time is needed to reach the lower margin
by the uniform speed and Lipschitz bounds. A limiting forward
window from this point therefore starts at level $e$ and stays
at most $e$. By (4) it is constant. This would give (3) at level
$e$, a contradiction.

For each point of $K$ take such late windows converging initially
to that point, now also requiring each whole tail to be within a
vanishing distance of its own accumulation set. This is possible
by compactness for each path separately. The limiting window lies
in $K$. Since the level is constant, (4) gives (3) everywhere in
$K$ by using constant windows. Finally a separation of $K$ into
two nonempty compact pieces of positive distance is impossible:
late paths would need to travel between disjoint neighborhoods
infinitely often with steps $O(\eta)$ while staying inside the
union. This proves connectedness. The negative level follows
from (1). None of these compactness arguments interchanges the
infinite training-time limit of a probability with a step limit.

## 3. Readout coordinates at critical directions

Put $-\gamma=2F(x)$ with $\gamma>0$ on $K$, and write
$x=(a,v)$ now in normalized coordinates. At (3) the averaged
gradient is $-\gamma x$. In particular
\[
       -\gamma v_j=a_j\bar h_j,\qquad
       -\gamma a_j=-(Ca)_j+H_j(v_j),
                                                               \tag{5}
\]
where $\bar h_j$ is an average of compatible half-gradients.
If $a_j=0$, then $v_j=0$ and $(Ca)_j=0$. The readout vector
cannot vanish identically since $x$ is a unit vector.
For two survivors with $C_{12}\ge\nu$, these implications
force both entries to be nonzero.

The resulting lower bound on the two absolute coordinates is
uniform over the specified limiting critical directions: the
matrices are bounded, the level is bounded away from zero by (1),
the masks are finite and compatibility has closed graph with
weak ties. Equivalently another subsequence with a coordinate
approaching zero in (5) would contradict the overlap condition.
Therefore for sufficiently small **fixed** steps all the actual
angular accumulation sets have both absolute readout coordinates
bounded below by a common $\kappa>0$. Otherwise a violating sequence
of steps tending to zero would produce just such a point of $K$.
On a late tail use $\kappa/2$; the bound $O(\eta)$ in (2) makes
a sign change impossible. This proves the stated consequence.

More generally one may use any compact family of limiting matrices
and gate classes for which no solution of (5) at the indicated
negative levels has a zero readout coordinate. The same conclusion
holds for all the readouts. A sufficient matrix test can be given
without choosing the convex weights. For the tying subspace $V_j$
of the $j$-th hidden component at $x$ let $w_j$ be the projection
of any compatible half-gradient onto $V_j$. Equation (5) implies
\[
         (\gamma^2 I-\gamma C-\operatorname{diag}\|w_j\|^2)a=0
\]
where the diagonal has entries $\|w_j\|^2$. Indeed
$v_j=-a_j w_j/\gamma$ by projection. One can check the nonzero
coordinate requirement on the finitely many resulting families
of matrix pencils. This sufficient test need not hold, in
particular on block diagonal families. No angular conclusion
at $C_{12}=0$ is inferred from positive overlap elsewhere.

For two survivors with positive overlap bounded below, every such
$K$ is actually a singleton. Its $\gamma>0$ is fixed. Each of the
finitely many pencils in (5) has nonzero off-diagonal entry
$-\gamma C_{12}$, hence kernel dimension at most one. Recovering
the hidden components by projection and normalizing leaves at most
two directions per pencil. Connectedness gives the assertion. In
particular angular accumulation diameters tend to zero uniformly
as the admissible step range shrinks. This does not prove convergence
of each normalized trajectory at a fixed step.

The compactness proof was independently checked in a separate AI
context. [The bounded convergence replay](verify_o8_multi_live.py)
checks finite inputs to the earlier block theorem. The compactness
and angular arguments here are classical.
