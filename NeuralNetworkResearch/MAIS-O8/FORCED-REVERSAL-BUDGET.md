# O8 — forcing a reversing unit beside an unbounded unit of fixed sign

**Theorem.** Fix $L\ge4$ and $0<\varepsilon\le1$. There is an
$\eta_0(L,\varepsilon)>0$ such that for any fixed
$0<\eta<\eta_0$ the following holds for the simultaneous update
with two training survivors and nonzero finite-time readouts.
Suppose one survivor is unbounded in parameter norm and its readout
eventually has a fixed sign. If the other survivor reverses its
readout sign infinitely often, that other survivor is bounded.

The same statement applies after discarding frozen units on a tail.
No size comparison, initial norm bound or coverage assumption is
required. At width two, under absolutely continuous initialization,
[the bounded survivor result](INTERACTING-BOUNDED-SURVIVORS.md)
then excludes even the bounded reversing case up to a null set.
Thus on the event that at least one unbounded unit eventually keeps
its sign, almost surely both signs stabilize. The theorem leaves
open unbounded trajectories with **no** such unit. The small step
threshold below is nonquantitative.

The proof first bounds growth of an infinitely reversing unit by
the residuals on examples activated by its partner, regardless of
the partner's sign. Only in Section 6 do we use the partner's sign
and divergence.

## 1. Setup and the estimate to be proved

The data are $x_j=(1,p_j,c_j)$, $0\le p_j\le L$,
$1\le c_j\le L$, $p_j\ne c_j$, with
$y_j=\operatorname{sgn}(c_j-p_j)$ and weights
$\omega_j=(1-\varepsilon)\mathbf1_{\{c_j=L\}}/L+\varepsilon/L^2$.
Write
\[
 B=2L+1,\quad B_0=2L,\quad N=L^2,\quad
 v=(0,-1,1),\quad \omega_*=\min_j\omega_j>0 .
\]
Thus $\|x_j\|\le B_0$, $1\le x_i\cdot x_j\le B^2$,
$1\le y_j v\cdot x_j\le L$, and the weights sum to one.
A gate is active exactly when its preactivation is strictly positive.

Use $(a,u)$ for the infinitely reversing unit, $(\tilde a,\tilde u)$
for the partner, $z_j=u\cdot x_j$, and $l_j=\tilde a[\tilde u\cdot x_j]_+$
for the partner logits. For the actual full-network residuals set
\[
 \begin{split}
 \beta_j&=\frac{\omega_j}{1+\exp(y_j(l_j+a[z_j]_+))},\\
 R&=\sum_{z_j>0}\beta_j,\qquad
 \widetilde R=\sum_{\tilde u\cdot x_j>0}\beta_j,\qquad
 h=\sum_{z_j>0}\beta_j y_j x_j,\qquad g=u\cdot h,\\
 A&=|a|,\quad X=a^2+\|u\|^2,\quad
 Y=\tilde a^2+\|\tilde u\|^2,\quad I=\|u\|^2-a^2 .
 \end{split}
\]
A prime denotes the next state and $\Delta$ its difference from
the current one. Time subscripts $k$ will be used where needed.
The equations and useful bounds are
\[
 \begin{split}
 \Delta a&=\eta g,\quad \Delta u=\eta a h,\quad
 \|h\|\le B_0 R,\quad v\cdot h\ge R,\\
 \Delta I&=\|\Delta u\|^2-(\Delta a)^2,\qquad
 I'\ge (1-\eta^2\|h\|^2)I,\\
 \|\Delta l\|_\infty&\le C_l\eta Y\widetilde R,\qquad C_l=3B^2 .
 \end{split}                                                   \tag{1}
\]
For the last bound use the companion equations with tildes,
$|\Delta\tilde a|,\|\Delta\tilde u\|\le\eta B\sqrt Y\,\widetilde R$,
the Lipschitz bound for the rectifier and $\eta B\le1$.

Put
\[
 Z=(1+X+Y)\widetilde R,\qquad Q=(\Delta a)^2+\eta Z,
 \qquad M_k^*=\max_{0\le i\le k}X_i .
\]
We will prove for all $k$
\[
       M_k^*\le C_{\rm init}+C\eta^{3/2}\sum_{i<k} Z_i .         \tag{2}
\]
Section 5.1 also gives the stronger coefficient $C\eta^2$ by
fixing the envelope penalty before choosing the step.
Throughout, $C$ may increase from line to line but depends only on
the data and fixed choices made from them. The finite nonnegative
$C_{\rm init}$ may also depend on the trajectory and step. Neither
depends on the time horizon. All segments of steps $[i,j)$ use
pre-step states $i,\ldots,j-1$ and have endpoint $j$. An infinitely
reversing unit stays live, so $R>0$.

## 2. Large readouts on a segment with small total $Q$

We first record a displacement bound, adapting
[the single-unit argument](REVERSAL-ENDPOINTS.md) to a subset of
examples. Take a constant pre-step sign $s$ and $A\le mM$ with
$m=3B/2$. Call examples with $y_j=s$ correct, and the others wrong.
Choose any fixed subset $\mathcal D$ and suppose all its wrong gates
start at most $wM$ after rectification, $w\ge0$. For $b>0$ put
\[
 D=\sum\eta A R,\qquad
 D_b=\sum\eta A\sum_{\substack{j\in\mathcal D,\ y_j=s\\z_j>bM}}\beta_j,
 \qquad D_{\rm out}=\sum\eta A\sum_{j\notin\mathcal D,\ z_j>0}\beta_j .
\]
Then
\[
 D\le C_1[(w+b+\eta)M+D_b+D_{\rm out}],\quad
 K_1=4+4B^2+2mB^2,\qquad C_1=\sum_{j=1}^{N+1}K_1^j .             \tag{3}
\]
Indeed, displacement from the start has norm at most $BD$ on
every prefix, and at least $D/\sqrt2$ at the end by projection
on $sv$. Let $D_0$ be the part of $D$ strictly before the latest
first activation of an initially inactive correct input in
$\mathcal D$, or zero if none. Each correct input of $\mathcal D$
used on the segment started with $z_j\ge-B^2D_0$. In telescoping
the squared displacement, the linear factor $s y_j(z_j-z_{j,\rm start})$
for an active wrong input of $\mathcal D$ is at most $wM$.
For correct inputs there with $z_j\le bM$ it is at most $bM+B^2D_0$.
For all remaining active inputs use $B^2 D$. The quadratic
correction is at most $\eta mB^2 M D$. Thus
\[
 D^2/2\le 2[(w+b)M+B^2D_0]D+2B^2D(D_b+D_{\rm out})+\eta mB^2 M D.
\]
After division, apply the same bound to the prefix defining $D_0$,
keeping $M$ and the initial state fixed. The latest first activation
moves strictly earlier, so at most $N$ recursions prove (3).

**Segment estimate.** There exist data constants $\delta>0$,
$M_0\ge1$ and a positive upper step bound such that whenever
$M\ge M_0$, the sign is constant at the pre-step states and
\[
         M/2\le A\le5M,\qquad \sum Q\le\delta M^2,              \tag{4}
\]
we have $D\le CM$. Moreover, if the starting magnitude is $M$,
it cannot reach $2M$ or more and then decline from that state by
at least $M/2$, including a decline to the segment endpoint.

Choose $\delta<1/16$. Every step has $|\Delta a|\le\sqrt\delta M$,
so the endpoint also has sign $s$ and magnitude at most $6M$.
By (1), each offset $l_j$ has total variation at most $C_l\delta M^2$.
Take $\mathcal D=\{j:|l_{j,\rm start}|\le2C_l\delta M^2\}$.
Every example outside it is active for the partner throughout.
Consequently on the segment and every subsegment
\[
 D_{\rm out}\le 2\delta M,\qquad
 \sum\eta\sum_{j\notin\mathcal D}\beta_j[z_j]_+\le 2B\delta M.    \tag{5}
\]
Here $A,\|u\|\le\sqrt X\le2X/M$. On $\mathcal D$ we have
$|l_j|\le3C_l\delta M^2$.

For clarity choose the auxiliary constants in the following order.
Let $\ell=\omega_*/2$. Choose $0<\tau<1$ so small that
$2\tau C_1\le1/10$ and $2\tau C_1(2+\tau)<1/16$.
Choose $0<\rho<\tau$ small, then $0<b\le\ell\rho/4$ small,
then $\delta$ and an upper bound on $\eta$ small, so that
\[
 \begin{split}
 3C_l\delta&\le\min(b,\rho)/4,\quad 2B\delta<1/16,\quad
 \eta+2\delta\le1,\\
 w_0&=\rho+5B^2\eta,\qquad
 w_0+2B^2 C_1(w_0+b+\eta+2\delta)\le\tau .
 \end{split}                                                   \tag{6}
\]
Finally choose $M_0$ large enough that for $M\ge M_0$,
\[
 e^{-bM^2/4}\le\ell/(2C_1),\qquad
 4/(eM)\le \ell\rho M/4 .
\]
A correct gate in $\mathcal D$ above $bM$ has signed margin at
least $Mz_j/4$, so their total residual is at most $e^{-bM^2/4}$
and their total contribution to $sg$ is at most $4/(eM)$.
A wrong gate there above $\rho M$ has residual at least $\ell$.

Let $W$ be the maximum rectified wrong gate in $\mathcal D$
(zero for an empty set). While $W>\rho M$,
\[
       \Delta(sa)\le -\eta\ell\rho M/2+2B\eta Z/M .             \tag{7}
\]
This uses the last two bounds, $bM$ for the small correct gates
together and the pointwise estimate behind (5). On the initial
portion before the first pre-step state with $W\le\rho M$,
or the entire segment if none, the number of steps times $\eta$
is bounded by a data constant by summing (7). Hence $D\le CM$
there and on each prefix the signed readout increases from its
start by at most $2B\delta M$.

On the remaining portion $W\le\tau M$ at every pre-step state.
Indeed a stretch with $W>\rho M$ enters with $W\le w_0M$ by
the one-step gate bound. Up to any state on this stretch, (3)
applies from its entrance and $D_b\le D/(2C_1)$ by the wrong
residual lower bound. Equations (5)–(6) give
$W\le w_0 M+B^2D\le\tau M$. Now on **any** subsegment of the
remaining portion apply (3) with cutoff $1$ in place of $b$.
Since $M/2\le A\le5M$, its signed readout change satisfies
\[
 \begin{split}
 \Delta_{\rm seg}(sa)
 &\ge D_1/5-2\tau D-2B\delta M\\
 &\ge D_1/10-M/8 .
 \end{split}                                                   \tag{8}
\]
For the first line, correct gates above $M$ contribute at least
$D_1/5$, and wrong gates inside $\mathcal D$ cost at most
$\tau M\sum\eta R\le2\tau D$. The second follows from (3), (5)
and (6). As the endpoint magnitude is at most $6M$, this gives
$D_1\le CM$, hence $D\le CM$. A rise from $M$ to $2M$ cannot
end in the initial portion by (7), and (8) bars the claimed
subsequent drop. This proves the segment estimate.

## 3. Summing large-readout intervals through a reversal

Fix an arbitrary finite horizon $n$ with $a_{n-1}a_n<0$. In the
pre-step states $0,\ldots,n-1$ take the maximal consecutive runs
with $A\ge M_0$ that reach $H=4M_0$. For each such run mark all
its steps and also its entering step from $A<M_0$ if present.
The marked intervals are disjoint. If $A_n\ge H$ and the last
step is still unmarked, mark it as a separate singleton. This
last step has $A_{n-1}<H$ and $(\Delta a_{n-1})^2\ge H^2$ by
reversal. Every unmarked step has both endpoints in $A\le H$.

We claim, writing $\mathcal H$ for the marked steps and $J_H$
for the number of marked intervals, that
\[
 \begin{split}
 M_0^2 J_H + M_0\sum_{\mathcal H}\|\Delta u\|
   &\le C_{\rm init}+C\sum_{\mathcal H}Q,\\
 \sum_{\mathcal H}\|\Delta u\|^2
   &\le C_{\rm init}+C\eta\sum_{\mathcal H}Q .                  \tag{9}
 \end{split}
\]
Consider the steps of a selected run, initially omitting its entering
step. Divide them successively into bands. From each new starting
magnitude $M\ge M_0$ stop just after the first step which

* leaves $[M/2,2M]$ in magnitude or reverses the sign,
* brings the sum of $Q$ in this band to at least $\delta' M^2$, or
* is the last step of the run.

Choose $0<\delta'<\min(1/16,\delta/10)$. Call a band expensive
if its sum reaches $\delta'M^2$, cheap otherwise, breaking
simultaneous stops in favor of expense. Through all but the last
step, (4) holds and gives $D\le CM$. The final step adds at most
$2\eta M$ to $D$. Each step has $\|\Delta u\|\le 2B\eta M$, so
\[
      \sum_{\rm band}\|\Delta u\|\le CM,\qquad
      \sum_{\rm band}\|\Delta u\|^2\le C\eta M^2.               \tag{10}
\]

A reversal is expensive because the last pre-step magnitude is at
least $M/2$. A cheap nonterminal band either exits down to less
than $M/2$, or exits up to a value $M'$ with
$2M<M'\le(2+\sqrt{\delta'})M$. A cheap upward exit immediately
followed by a cheap downward exit is impossible even if the latter
is terminal. Together their pre-step magnitudes lie in
$[M/2,5M]$, the sign is fixed and their total $Q$ is at most
$\delta'(1+(2+\sqrt{\delta'})^2)M^2<\delta M^2$.
They would rise to $M'$ and then drop by more than $M'/2$,
contrary to Section 2.

Here is the resulting summation in detail. In a maximal string of
cheap bands the starting magnitudes first decrease by factors
greater than two and then increase by factors greater than two,
allowing either part to be empty. Thus the sum of their squares
is bounded by twice the sum of the two endpoint squares. If an
expensive band follows, the last cheap band's starting square is
controlled as follows. For an upward exit it is at most the next
starting square. For a downward exit there could have been no
earlier upward exit in this string, so it is at most the first
starting square. If the string ends the run, its final step must
enter $A<M_0$, since a horizon end is a reversal. An earlier
upward exit would make the last start at least $2M_0$ and thus
force a downward exit, impossible. Here again the last starting
square is at most the first. For a string immediately following
an expensive band of scale $M$, the first starting square is at
most $8M^2+2(\Delta a_{\rm last})^2$, using that band's final
step. Each expensive scale squared is bounded by its own total
$Q$ divided by $\delta'$.

It remains to pay for the first scale of each run. A run starting
at time zero costs at most $C_{\rm init}$ for this scale. For a
later starting magnitude $M\ge3M_0/2$, the entering step has
$(\Delta a)^2\ge M^2/9$. If $M<3M_0/2$ there must be at least
one expensive band. Otherwise the entire run is a terminal cheap
string without an upward exit before its last band, and all pre-step
magnitudes are at most $2M<4M_0$. This contradicts selection of
the run. That expensive band pays for the first scale since all
band scales are at least $M_0$.

These estimates bound the sum of all squared band scales by
$C_{\rm init}+C\sum_{\mathcal H}Q$ with bounded multiplicity.
Each run has at least one band. Each entering step adds at most
$\eta B M_0$ of hidden displacement, and the possible extra
singleton adds at most $\eta BH$ and pays for itself. Now (10)
and $M_0 M\le M^2$ give both parts of (9).

## 4. Bounded readouts with arbitrary partner size

We work on steps with $A,A'\le H$. For any logit vector $l$ put
\[
 \mathcal L(l)=\sum_j\omega_j\log(1+e^{-y_jl_j}),\qquad
 G(a,u,l)=\mathcal L(l)-\mathcal L(l+a[z]_+).
\]
Write $c(a)$ for clipping to $[-H,H]$. On **all** states define
\[
 \begin{split}
 \lambda&=\eta^{-1/2},\qquad
 P(a,u,l)=\max_{|b|\le H}\left[G(b,u,l)-\frac\lambda2(b-c(a))^2\right],\\
 V&=I-K\eta\big(P+\mu c(a)^2\big).
 \end{split}                                                   \tag{11}
\]
Fix the data constants
\[
 \ell_0=\omega_*/4,\quad r=\omega_* /(1+e^2),\quad
 p_0=1/(4\sqrt2 B),\quad d=r\sqrt{\ell_0}/16,\quad J_0=2B^2+1 .
\]
Take $K\ge1$ large enough that
\[
 Kr^2/8-4Kd^2/\ell_0>J_0,\qquad
 2d\sqrt K\,p_0/H^2>J_0,\qquad \mu=d/\sqrt K .                  \tag{12}
\]
The first choice is possible since $4d^2/\ell_0=r^2/64$.

### 4.1. A uniform envelope estimate

Let $J=G(a,u',l)-G(a,u,l)$, the hidden gain with the old readout
and old offset. We claim, for all sufficiently small steps with
$A,A'\le H$,
\[
 \frac{V-V'}{\eta^2}\ge
 \frac34g^2-2B^2 A^2R^2+KJ/\eta+2K\mu ag-C_K Z,\qquad
 |J|\le\eta B^2 A^2R .                                         \tag{13}
\]
The second bound follows from the $BA$ Lipschitz constant in $u$.
For the first, let $\hat b$ be the maximizer in (11). At fixed
$u,l$ write $g(b)=\partial_b G(b,u,l)$ and $\beta_j(b)$ for
the corresponding residuals. Variation toward $a$ is feasible, so
$g(\hat b)(\hat b-a)\ge\lambda(\hat b-a)^2$. Since $g(b)$ is
nonincreasing, $|\hat b-a|\le |g|/\lambda$, $(\hat b-a)g\ge0$
and $|g(\hat b)-g|\le|g|$, also when $\hat b=a$.
Each $y_j\beta_j(b)$ is nonincreasing. Thus
\[
 \sum_j[z_j]_+|\beta_j(\hat b)-\beta_j(a)|=|g(\hat b)-g|\le |g|.
\]
The sigmoid has Lipschitz constant $1/4$, so the individual
differences are at most $\omega_j|\hat b-a|[z_j]_+/4$.
Cauchy–Schwarz with the weights gives
\[
 \sum_j|\beta_j(\hat b)-\beta_j(a)|
 \le \tfrac12\sqrt{|\hat b-a|\,|g|}
 \le \tfrac12\eta^{1/4}|g|.                                   \tag{14}
\]
This estimate allows cancellations of arbitrarily large logits.

Along the hidden segment, for either fixed scalar the sum of
absolute residual changes from the start is at most
$HB\|\Delta u\|/4\le HB^2\eta A R/4$. On each smooth piece the
difference between the hidden gradients at $\hat b$ and at $a$
therefore has norm at most
\[
 B|\hat b-a|+HB\big(\eta^{1/4}|g|/2+HB^2\eta A R/2\big).
\]
The gate masks agree for the two scalars along this segment.
A gate identically zero has zero directional derivative.
Integrating and using $\|\Delta u\|\le B\eta A R$ bounds the
difference of hidden gains by
$C\eta(\eta^{1/4}A R|g|+\eta A^2 R^2)$ for $\eta\le1$.
Evaluate the next envelope at the old maximizer. The change of
the penalty gives
$\lambda(\hat b-a)\eta g-\lambda\eta^2g^2/2$, and the change of
offset costs at most $2\|\Delta l\|_\infty$. Hence
\[
 P'-P\ge J-C\eta(\eta^{1/4}A R|g|+\eta A^2R^2)
              -\lambda\eta^2g^2/2-2C_l\eta Z .
\]
Use (1), and retain $2K\mu ag$ from the change of $c(a)^2$.
For fixed $K$, the mixed error after division by $\eta^2$ costs
at most $g^2/8+C K^2\sqrt\eta A^2 R^2$ by Young's inequality.
The term $K\lambda\eta g^2/2$ costs at most $g^2/8$ for small
steps. Decrease the step bound further so the other errors fit
in $B^2 A^2R^2$. This proves (13) with $C_K=2KC_l$.

Call an input covered when the partner activates it, and uncovered
otherwise. The total absolute contribution of covered inputs to
$ag$ is bounded by $B A\|u\|\widetilde R\le B Z$. If an uncovered
wrong gate is active then $R\ge\omega_*/2$. Therefore, writing
$x_-=\max(0,-x)$,
\[
 2K\mu(ag)_-\le g^2/4+(4K^2\mu^2/\ell_0)A^2 R+2K\mu B Z .       \tag{15}
\]
With (13) this also gives the one-step bound
\[
        (V-V')/\eta^2\ge g^2/2-C(A^2R+Z).                      \tag{16}
\]

### 4.2. Complete blocks

Set $C_*=1+2K\mu(B+1)$. There are an integer $T\ge1$ and a
positive upper step bound such that every segment with $A\le H$
at both ends of every step and $T\le S=\sum R\le T+1$ satisfies
\[
 \frac{V_{\rm start}-V_{\rm end}}{\eta^2}
 \ge\sum \big(g^2/4+A^2R^2-(C_K+C_*)Z\big).                   \tag{17}
\]
The symbol $S$ in Section 4 refers only to a block's residual sum.
Suppose this assertion fails. For successive integers $T\to\infty$
choose violating segments with $\eta T\to0$. Put $M=\max A$
over each segment's pre-step states, so $0<M\le H$. From (13),
\[
 \tfrac12\sum g^2+K\sum J/\eta+2K\mu\sum ag+C_*\sum Z
      < J_0\sum A^2R^2\le J_0 M^2 S .                          \tag{18}
\]
The $J$ bound in (13) and (15) imply
\[
        \sum g^2+\sum |ag|+\sum Z=O(M^2 S).                    \tag{19}
\]
Indeed, after bounding the negative part, the left side retains
$\tfrac14\sum g^2+2K\mu\sum(ag)_++\sum Z$ up to $O(M^2S)$.
Then (15) bounds the sum of the negative parts as well.

Since $|\Delta(a^2)|\le2\eta|ag|+\eta^2g^2$, the ratio $A/M$
tends to one uniformly, including at the endpoint.
Also $\max|\Delta a|/M=O(\eta\sqrt S)=o(1)$, so each segment has
constant sign. Pass to a subsequence with common sign $s$. We have
\[
    \sum\|\Delta u\|\le B\eta M S,\qquad
    \sum\|\Delta l\|_\infty=O(\eta M^2 S)=o(1).                 \tag{20}
\]

### 4.3. The limiting hidden gain

We justify compactness with varying offsets in detail. Interpolate
$\theta=(u-u_{\rm start})/(\eta M S)$ linearly on the partition
of $[0,1]$ with step lengths $R/S$. The velocity on a step is
$s(A/M)h/R$, bounded by $B$ with $sv$ projection at least $A/M$.
The mesh is at most $1/S$. Take a uniformly converging subsequence
of these paths and denote the limit by $\theta$ as well. Integrating
the projection bounds on subintervals gives
\[
          sv\cdot\dot\theta\ge1,\qquad
          1/\sqrt2\le\|\dot\theta\|\le B\quad\text{a.e.}         \tag{21}
\]

Pass to further subsequences for the initial $l_j$ and
$z_j/(\eta M S)$ to have extended-real limits, calling the latter
$\gamma_j$. For each index with finite limiting $l_j$, take a
limit $b_j$ of its initial residual. These residuals converge
uniformly to $b_j$ throughout the block, including evaluations on
each hidden segment with the old readout and offset. Indeed (20)
controls the variation of $l_j$ and the effect of hidden changes
on margins at bounded readout. At a fixed gate, variation of
$\log A$ costs a uniformly bounded factor in the residual for
bounded offsets. To see this, with $q=y_j(l_j+a[z_j]_+)$ the
absolute derivative is at most
$\omega_j(|q|+|l_j|)e^{-|q|}$. Use $A/M\to1$ uniformly.

For every index with divergent offset set $b_j=0$, without assuming
uniform convergence of its residual. If such indices exist then
they stay covered throughout the blocks by (20), and $\min Y\to\infty$
since $|l_j|\le BY/2$. Consequently
\[
      \sum\widetilde R\le \frac{\sum Z}{1+\min Y}=o(S)           \tag{22}
\]
by (19). Thus the sum over the steps of the divergent indices'
pre-step residuals is $o(S)$. Write $e_k$ for that sum over
indices at step $k$, and set $e_k=0$ in their absence.

For finite $\gamma$ define
$\psi_\gamma(q)=[\gamma+q]_+-[\gamma]_+$, and set
$\psi_{+\infty}(q)=q$, $\psi_{-\infty}(q)=0$. Then
\[
 \begin{split}
 F(\theta)&=\sum_j s y_j b_j\,\psi_{\gamma_j}(x_j\cdot\theta),\\
 \frac{\sum J}{\eta M^2 S}
     &\longrightarrow F(\theta(1))-F(\theta(0)).                \tag{23}
 \end{split}
\]
In the integral for each hidden gain, replace $a$ by $sM$ and
the finite-offset residuals by $b_j$. Uniform coefficient errors
$o(M)$ times the total hidden path length in (20) give normalized
error $o(1)$. The divergent-offset residual sum along the hidden
step is at most $e_k+C\eta M^2 R_k$ by the sigmoid Lipschitz
bound. Its normalized gain contribution in absolute value is at
most
\[
        \frac C S\sum_k R_k(e_k+C\eta M^2R_k)=o(1)
\]
by (22). After these replacements the changes of the rectifiers
telescope. The shifted rectifier differences converge uniformly
on bounded arguments, proving (23).

Mark each partition interval by the active pre-step mask
$\mathcal M$ of the reversing unit and by light ($R<r$) or heavy
($R\ge r$). Extract weak limits of the finitely many category
indicators and of their products with the velocities. For example
extract uniform limits of their bounded Lipschitz primitives, then
differentiate. This gives convergence against interval indicators,
hence against integrable functions by boundedness and approximation.
Almost everywhere the limiting proportions are nonnegative and sum
to one. The limiting vector fields sum to $\dot\theta$ and have
norm at most $B$ times the respective proportions. Write $p(t)$
for the total light proportion.

For each mask put
\[
       r_{\mathcal M}=\sum_{j\in\mathcal M} b_j,\qquad
       h_{\mathcal M}=\sum_{j\in\mathcal M} s y_j b_j x_j .
\]
On steps of this mask, the finite-offset part of $R$ is
$r_{\mathcal M}+o(1)$ uniformly, and the remaining part is at
most $e_k$. When $r_{\mathcal M}>0$, the velocity differs from
$h_{\mathcal M}/r_{\mathcal M}$ by at most $o(1)+C_{\mathcal M}e_k$
using $R\ge r_{\mathcal M}/2$. The integrated error tends to zero
since $\sum R_k e_k/S\le\sum e_k/S=o(1)$. Thus the limiting field
of each such category equals its proportion times that quotient.
If $r_{\mathcal M}<r$, any heavy step in the mask needs
$e_k\ge(r-r_{\mathcal M})/2$ eventually, so its total limiting
heavy proportion is zero. For a zero-residual mask we only need
the general speed bound on its light contribution.

At almost every time, call an input positive, negative or tied
according to $\gamma_j+x_j\cdot\theta(t)$, with the natural
infinite conventions. Any occupied mask (positive limiting
proportion) contains all positives and excludes all negatives by
uniform convergence on compact subintervals of the strict regions
and the vanishing mesh. On each tie set $x_j\cdot\dot\theta=0$
almost everywhere by the level-set derivative property of absolutely
continuous functions. Let $\Pi$ project orthogonally to the common
perpendicular space of all ties at that time and put
\[
             w=\Pi\sum_{j\ {\rm positive}}s y_j b_j x_j .
\]
Then $\Pi\dot\theta=\dot\theta$, every occupied mask has
$\Pi h_{\mathcal M}=w$, and $(F\circ\theta)'=w\cdot\dot\theta$.
If $w\ne0$ all occupied masks have $r_{\mathcal M}>0$.
Projecting their velocities gives $w$ times a weighted average
of $1/r_{\mathcal M}$, at least one. For $w=0$ the gain
derivative vanishes. The heavy contributions to projected speed
are at most $\|w\|/r$ in total. Thus
\[
       (F\circ\theta)'\ge\|w\|^2,\qquad
       1/\sqrt2\le\|\dot\theta\|\le\|w\|/r+B p(t)
       \quad\text{a.e.}                                        \tag{24}
\]
In particular the limiting gain is nonnegative. If
$\int_0^1 p\le p_0$, integrating (24) gives
$\int_0^1\|w\|\ge r(1/\sqrt2-Bp_0)$ and hence gain at least
$r^2/8$ by Cauchy–Schwarz.

### 4.4. Contradiction for bad blocks

Use a further subsequence of one of the following two types.

* A wrong gate of the reversing unit is active at every pre-step
  state of the block and its example is uncovered at least once.
  Its offset is then uniformly $o(1)$ by (20). Its residual is
  at least $\ell_0$ throughout for large blocks, so $p=0$ and
  the number of steps is at most $S/\ell_0$. On all steps
  $2K\mu ag\ge-g^2/4-4Kd^2 A^2$. Dividing (18) by $M^2S$, the
  left side has lower limit at least $Kr^2/8-4Kd^2/\ell_0>J_0$.
* Every wrong input that is uncovered at least once is inactive
  for the reversing unit somewhere in the block. By (20) every
  such rectified gate is at most $B^2\eta M S$. Thus at each
  step the uncovered wrong terms in $ag$ cost at most
  $B^2\eta M^2 S R$. On a light step there is no uncovered
  active wrong input and each uncovered active correct input
  satisfies $Az_j>1$, by $r<\omega_* /(1+e)$. The covered terms
  cost at most $B Z$ and the covered part of $R$ is at most $Z$.
  Therefore at every step
  \[
         ag+(B+1)Z\ge R\,\mathbf1_{\{R<r\}}-B^2\eta M^2 S R .
  \]
  The last term summed and divided by $M^2 S$ is $o(1)$. The
  normalized light sum has lower limit at least
  $(\int_0^1 p)/H^2$ since the partition weights are $R/S$
  and $M\le H$. By the choice of $C_*$ the left side of (18)
  after normalization has lower limit at least $K$ times the
  gain in (23) plus $2K\mu(\int_0^1 p)/H^2$. If $\int p\le p_0$
  the gain alone contradicts (18), and if $\int p>p_0$ the
  second term suffices by (12).

This proves (17) with $T$ fixed from now on.

## 5. The forcing estimate

On the horizon of Section 3 there are at most $J_H+1$ stretches
of unmarked steps. Divide each from its beginning into complete
blocks, stopping at the first step reaching total $R$ at least
$T$. Since $R\le1$, apply (17) on every such block. On the
possible remainder use (16) with $\sum R<T$. The total increase
of $V$ on unmarked steps is at most
\[
 -\tfrac14\sum_{k\notin\mathcal H}(\Delta a_k)^2
    +C\eta^2\sum_{k\notin\mathcal H} Z_k+C\eta^2H^2 T(J_H+1),    \tag{25}
\]
where all sums are restricted to $0\le k<n$.

For each marked interval compare its two endpoints directly in
(11). For fixed clipped center, the envelope is $BH$-Lipschitz
in $u$ and $2$-Lipschitz in $l$ for the supremum norm. Changing
the center costs at most $2\lambda H^2$, since each penalty lies
in $[0,2\lambda H^2]$. Thus the total possible increase of $V-I$
on the marked intervals is at most
\[
  K\eta\left[
    BH\sum_{\mathcal H}\|\Delta u\|
    +2C_l\eta\sum_{\mathcal H}Z
    +(2\lambda+\mu)H^2 J_H\right].
\]
Use the exact $\Delta I$ in (1) on these intervals. By (9),
$H=4M_0$, $\lambda=\eta^{-1/2}$ and (25),
\[
       V_n\le C_{\rm init}
          -\tfrac14\sum_{i<n}(\Delta a_i)^2
          +C\sqrt\eta\sum_{i<n} Q_i .                          \tag{26}
\]
All coefficients in the last term depend only on the data,
including the fixed $T$. In particular this bounds the penalty
changes even when neither endpoint of a marked interval has
bounded hidden norm.

Require $C\sqrt\eta\le1/8$ in (26). Since
$P(a,u,l)\le BH\|u\|$ by the loss Lipschitz bound, we have
\[
        I_n\le C_{\rm init}+C\eta\sqrt{X_n}
                         +C\eta^{3/2}\sum_{i<n} Z_i .           \tag{27}
\]
At any reversal step $k$, both $A_k$ and $A_{k+1}$ are at most
$\eta B\|u_k\|$ and $\|u_{k+1}\|\ge(1-\eta^2 B^2)\|u_k\|$.
For $\eta B\le1/4$ this gives $X_{k+1}\le2I_{k+1}$.
Our horizon $n=k+1$ includes the reversal step, so Young's
inequality absorbs the middle term of (27) and yields
\[
        X_n\le C_{\rm init}+C\eta^{3/2}\sum_{i<n}Z_i            \tag{28}
\]
at every such horizon.

To extend this to all intermediate times we recall the excursion
bound from [the square-gradient proof](SQUARE-GRADIENT-REVERSAL-BUDGET.md).
For clarity, $I\ge0$ from the first reversal onward by (1).
From a post-reversal state $n$ up to the next pre-reversal state,
put $s=\operatorname{sgn}a_n$, $t=sv\cdot u$,
$D=t-t_n\ge0$, $U=\|u_n\|$. We have
$\Delta t\ge\eta A R$, $A\le\|u\|$ and
$\Delta I\le\eta B^2 A\Delta t$. Hence
\[
 \|u\|\le U+B_0D,\qquad I\le U^2+\eta B^2(UD+B_0D^2/2).
\]
If $t\ge16BU$, then $D\le9t/8$ and
$\|u\|\le B_0t+2BU\le Bt$. For $\eta\le1/(8B^3)$,
\[
 I/t^2\le 1/(256B^2)+(9/(128B)+81B_0/128)/(8B)<1/8 .
\]
This places the unit in the invariant
[sign-lock cone](BOUNDED-OFFSETS-AND-DIAGONAL.md), contradicting
the next reversal. Thus $t<16BU$ throughout, and
$A,\|u\|\le20B^2 U$. Applying (28) at the preceding post-reversal
state, allowing for the finite initial prefix and taking historical
maxima proves (2).

### 5.1. A fixed penalty gives a stronger forcing coefficient

For later use, (2) holds even with $\eta^{3/2}$ replaced by
$\eta^2$. Indeed, after (12) fix
\[
 \lambda\ge\max\{1,4K^2B^2(1+H/2)^2\}
\]
independently of the step in (11), and take
$K\lambda\eta\le1/4$, $KH^2 B^2\eta\le1$. In (14) replace
$\eta^{1/4}$ by $\lambda^{-1/2}$. Using the displayed hidden
gradient bound immediately after (14) and
$\lambda^{-1}\le\lambda^{-1/2}$, the error from comparing hidden gains in
$(V-V')/\eta^2$ is at most
\[
 \begin{split}
 &K B^2(1+H/2)A R|g|/\sqrt\lambda
       + K H^2 B^4\eta A^2 R^2/2\\
 &\le g^2/8+
 \big(2K^2 B^4(1+H/2)^2/\lambda+K H^2 B^4\eta/2\big)A^2R^2
 \le g^2/8+B^2 A^2R^2 .
 \end{split}
\]
The quadratic penalty error is still at most $g^2/8$, so (13)
and all block estimates persist. Now the marked-interval center
cost $K\eta(2\lambda+\mu)H^2 J_H$ is bounded by
$C_{\rm init}+C\eta\sum_{\mathcal H}Q$. Every other positive
error term in (26) already obeys that order using the full sum
of $Q$. Thus (26) holds with $C\eta$ in place of $C\sqrt\eta$,
and (27), (28) and (2) hold with $C\eta^2$ as claimed. Below
we use only the weaker version (2).

## 6. Comparison with the unbounded partner

Assume now that the partner is unbounded and eventually keeps its
sign. For negative sign, negate both readouts and all labels, and
exchange the two nonconstant coordinates of inputs and hidden
vectors, keeping each weight with its example. This preserves
margins, norms, gate activations and the update in transformed
variables. The oriented grid is then $1\le p\le L$, $0\le c\le L$,
$p\ne c$, still with $y=\operatorname{sgn}(c-p)$. In either
orientation put $\mathcal R=\{j:c_j>p_j\}$ and
$\mathcal W=\{j:p_j>c_j\}$. From here on correct and wrong refer
to these two sets, independently of the reversing unit's sign.

Reset time to a tail of the [cone entry theorem](BOUNDED-OFFSETS-AND-DIAGONAL.md).
For the positive partner readout and $t=v\cdot\tilde u$ we have
\[
  t\to\infty,\quad t/2\le\tilde a\le mt,\quad
  \|\tilde u\|\le Bt,\quad |\tilde u_0|\le5t/4,\qquad
  \eta\tilde a\widetilde R\le\Delta t
      \le L\eta\tilde a\widetilde R .
\]
The subscript on $\tilde u_0$ denotes the intercept, whose absolute
increments are at most $\Delta t$. With $S_k=t_k^2$ and the step
small enough that $(1+L\eta m)^2\le2$,
\[
   Y_k\le (B^2+m^2)S_k,\quad
   \Delta S_k\ge\eta S_k\widetilde R_k,\qquad S_{k+1}\le2S_k.    \tag{29}
\]
Apply (2) from the reset. For some data constant $C_2$ and
$q=C_2\sqrt\eta$ this gives
\[
  1+M_k^*\le C_{\rm init}
     +q\sum_{i<k}\left(1+\frac{1+M_i^*}{S_i}\right)\Delta S_i . \tag{30}
\]
Take $q\le1/2$. For $D_k=\max_{0\le i\le k}(1+M_i^*)/S_i$,
divide (30) at each time through $k$ by its own $S$ and use
monotonicity. This gives $D_k\le C_{\rm init}/S_0+q(1+D_k)$,
uniformly bounding $D_k$. Put $d_*=\limsup (1+M_i^*)/S_i$.
For any $\alpha>d_*$ the ratios in (30) are eventually below
$\alpha$. The finite prefix contributes zero after division
by $S_k\to\infty$ and passage to the limit. Thus
$d_*\le q(1+\alpha)$ and $d_*\le q/(1-q)\le2q$.
In particular, on a tail,
\[
      X_k\le M_k^*\le3q S_k,\qquad
      |a_k[z_j(k)]_+|\le (3Bq/2)S_k\quad\text{for every }j .    \tag{31}
\]

### 6.1. Coverage for this quantitative ratio

Here a step-dependent smallness threshold from a qualitative
historical estimate would be insufficient. We give the required
comparison explicitly. Set $\sigma=\eta^{1/4}$ and take $\eta$
small enough that $3Bq/2\le\sigma/4$.
Write $\tilde z_j=\tilde u\cdot x_j$ and
$\widetilde W=\max_{j\in\mathcal W}[\tilde z_j]_+$.
At every late step with $\widetilde W\ge\sigma t$, a wrong
logit is at least $\sigma t^2/4$ by (31), so
$\widetilde R\ge\ell$. On a stretch of such steps, take
$T$ equal to the final $t$. Correct gates above $\sigma T$
have total residual at most $\exp(-\sigma t T/4)$ at each step,
again by (31) and $t\le T$. Apply (3) to the partner, with
$M=T$, $\mathcal D$ the entire grid, $b=\sigma$ and
$D=\sum\eta\tilde a\widetilde R$. For fixed $\eta$ and a
sufficiently late tail this gives $D_b\le D/(2C_1)$ on all
such stretches.

An initial stretch already above threshold at the start of this
tail cannot persist forever. On each prefix starting at $t_0$,
$\widetilde W_{\rm start}\le B^2t_0$ gives
\[
       (T-t_0)/L\le D\le 2C_1[B^2 t_0+(\sigma+\eta)T].
\]
Take $2LC_1(\sigma+\eta)\le1/2$, which forces $T=O(t_0)$
contrary to divergence on an infinite stretch. Every subsequent
stretch enters from below threshold, hence has
$\widetilde W_{\rm start}\le(\sigma+mB^2\eta)t_{\rm start}$.
Using (3) on prefixes up to each state on such a stretch gives
eventually
\[
 \widetilde W\le\xi t,\qquad
 \xi=\sigma+mB^2\eta+
    2B^2 C_1\big(2\sigma+(mB^2+1)\eta\big).                    \tag{32}
\]
Require $\xi\le1/[16L(2L+3)]$.

We can now apply [Section 3 of the quiet-stretch proof](QUIET-STRETCH-EXCLUSION.md#3-every-correct-gate-is-eventually-large)
verbatim with (32). Its inputs are the cone bounds, the actual
update, $\widetilde W\le\xi t$ and one-step changes of each gate,
$t$, $\tilde u_0-\tilde u_2$ and $\tilde u_0+t/2$ bounded in
absolute value by $\xi t$. The latter follow from
$\eta\tilde a\le m\eta t$, the input bounds and $\xi\ge mB^2\eta$.
For specificity the argument is as follows.

Write $d=\tilde u_0/t$, $r_1=\tilde u_1/t$, so
$\tilde z_{pc}/t=d+c+(p+c)r_1$. Both grids contain $x_{21}$ and
$x_{L,L-1}$ among wrong examples. The quantity
$D_0=\tilde u_0-\tilde u_2$ can increase only if a wrong example
with $c\ge2$ is active, since its coefficients are $y_j(1-c_j)$.
At such a step $d+c>0$ and
$r_1>-(d+c)/(p+c)\ge-1/2-(d-1/2)/(2c+1)$.
Using $\tilde z_{21}\le\xi t$ gives $d-1/2\le5\xi/2$ and
$D_0/t=d-1-r_1\le3\xi$. After the step $D_0\le4\xi t'$.
Between these steps $D_0$ cannot increase, so eventually
$D_0\le5\xi t$ and $4(d-1/2)=(\tilde z_{21}+3D_0)/t$ gives
$d\le1/2+4\xi$.

Put $Y_0=\tilde u_0+t/2$ and $x_*=x_{L,L-1}$ here only.
In the region $Y_0<-2L\xi t$ any active wrong example gives
\[
 r_1+1/2>(1-Y_0/t)/(p+c),\qquad
 \tilde z_*/t>(1-Y_0/t)\big[(2L-1)/(p+c)-1\big].
\]
Thus only $x_*$ can be active among the wrong examples, since
all others have $1\le p+c\le2L-2$. There
$F_0=Y_0-\tilde z_*/\|x_*\|^2$ increases by at least
$\Delta t/(2L)$. Each correct input contributes coefficient
$1+(c-p)/2-x_*\cdot x_{pc}/\|x_*\|^2\ge1/2$ in units
$\eta\tilde a\beta_j$ since $x_*\cdot x_{pc}\le\|x_*\|^2$,
and $x_*$ contributes $1/2$. The region cannot persist forever,
since then $F_0\to\infty$ excludes $x_*$ and $Y_0$ cannot
decrease, while $t\to\infty$. At each later entry
$Y_0\ge-(2L+1)\xi t$ and $F_0\ge-(2L+2)\xi t$ by (32).
This lower bound on $F_0$ persists in the region. When $x_*$
is active $Y_0\ge F_0$ and drops by at most $\xi t$ on that step.
Otherwise $Y_0$ cannot decrease. Thus eventually
$d\ge-1/2-(2L+3)\xi$.

Whenever a wrong gate is active,
$r_1+1/2>(1/2-d)/(p+c)$ for that gate. Each correct gate divided
by $t$ is then at least $1/(2L)-(2L+3)\xi$ if $d\le1/2$ and
at least $1-8L\xi$ otherwise. Indeed its normalized expression is
$d+(c_j-p_j)/2+(p_j+c_j)(r_1+1/2)$, with
$1\le p_j+c_j\le2L$. This gives a lower bound $t/(4L)$ for the
gate and $t'/(8L)$ immediately after the step. On steps without
wrong activations all gates grow by at least $\Delta t/L$ since
all input products are at least one. Such steps cannot persist
forever because $t\to\infty$. Consequently on a tail
\[
        \tilde z_j\ge t/(8L),\qquad l_j\ge S/(16L)
                           \quad(j\in\mathcal R).               \tag{33}
\]

### 6.2. Summability between reversals

We finish with the excursion argument of
[the smaller-group estimate](SMALLER-REVERSING-GROUPS.md),
now on an entire tail. Let $\kappa=1/(32L)$ and
$\gamma=3Bq/2$, requiring $4\gamma<\kappa$. Write
$P_k^{\rm c}=\sum_{j\in\mathcal R}\beta_j(k)$ and
$b_k=\ell e^{-\gamma S_k}$. Equations (29), (31) and (33) give
\[
 P_k^{\rm c}\le e^{-\kappa S_k},\qquad
 \beta_j(k)\ge b_k\ (j\in\mathcal W),\qquad
 \Delta S_k\ge\eta S_k P_k^{\rm c}.                            \tag{34}
\]
The wrong bound uses only $l_j\ge0$ and (31). In particular
$P_k^{\rm c}/b_k$ and $P_k^{\rm c}/b_{k+1}$ tend to zero.

For the reversing unit put $W=\max_{j\in\mathcal W}[z_j]_+$
and $R_W=\sum_{j\in\mathcal W,\ z_j>0}\beta_j$.
Whenever $W>0$ on this tail, $R_W\ge b_k$, and eventually
\[
       -h\cdot x_j\ge R_W/2\quad\text{for all }j,\qquad
       \|h\|\le2B R_W .                                        \tag{35}
\]
Indeed the correct contributions to the inner products are at
most $B^2 P_k^{\rm c}$ and every active wrong contribution has
magnitude at least its residual.

If $W=0$ at a late step and $a<0$, all gates are nonincreasing
until the readout becomes positive, still with $W=0$, or stays
negative forever. If $W=0$ and $a>0$, then $a'\ge a$ and
$W'\le\eta B^2 aP_k^{\rm c}$. If $W'>0$, on the following
step (35) decreases every gate by at least $\eta a' b_{k+1}/2$,
enough to restore $W=0$ since $P_k^{\rm c}/b_{k+1}\to0$.
That step loses at most $\eta W'\le\eta^2 B^2 aP_k^{\rm c}$
of readout, preserving positivity. This one- or two-step induction
rules out infinitely many reversals from a late $W=0$. Hence
$W_k>0$ throughout a tail.

There $W$ increases on negative steps and decreases on positive
steps, with
\[
            \|\Delta u_k\|\le4B|W_{k+1}-W_k|                  \tag{36}
\]
by (35). For an increasing step use the initial maximizing gate,
and for a decreasing step the final one. At a negative-to-positive
crossing $i$,
\[
  A_i<\Delta a_i\le\eta(B\sqrt{X_i}\,P_i^{\rm c}-b_i W_i).
\]
Since $W_{i+1}\le W_i+\eta B^2 A_i$, (31) implies
$W_i+W_{i+1}\le C\sqrt{S_i}\,P_i^{\rm c}/b_i$.
These bounds are square summable over crossings. In fact by (34)
the sum over **all** late steps satisfies
\[
 \sum_i S_i (P_i^{\rm c})^2/b_i^2
 \le \frac{1}{\eta\ell^2}
       \sum_i \Delta S_i\,e^{-\kappa S_i/2}
 \le \frac{1}{\eta\ell^2}\int_0^\infty e^{-\kappa x/4}\,dx ,
\]
where $S_{i+1}\le2S_i$ justifies the last comparison.

Between successive negative-to-positive crossings $i,j$,
on the steps $[i,j)$ the sequence $W$ first rises to $W_{i+1}$,
then decreases and then increases to $W_j$ (a part can be empty).
Its total variation is at most $2W_{i+1}+W_j$. By (36), the sum
of squared hidden increments over this interval is at most
$16B^2(2W_{i+1}+W_j)^2$. Each crossing occurs in at most two
bounds, so $\sum\|\Delta u\|^2<\infty$. By (1), $I$ is bounded
above. At each post-reversal state $X\le2I$, and the excursion
bound in Section 5 controls all intervening states. This proves
boundedness and the theorem.

## 7. Order of choices and scope

Fix the data first, then the constants in (3)–(6), $M_0$,
$\delta'$ and $H$, followed by (12) and the one-step bound (13).
The compactness proof gives a fixed $T$ and step bound in (17).
With these fixed, take the step sufficiently small for (26)–(29),
the cone theorem, $q\le1/2$, $3Bq/2\le\eta^{1/4}/4$,
$2LC_1(\eta^{1/4}+\eta)\le1/2$, the bound on $\xi$ in (32)
and $4\gamma<\kappa$. These are compatible as $\eta\downarrow0$.
The starts of tails may depend on the trajectory and the fixed
positive step. None of the step bounds does.

For the almost-sure consequence also take the step in the range
of the bounded survivor theorem linked at the start. Finite-time
zero readouts are null by the absolute-continuity argument in
[the finite-decision note](ZERO-DIVERSITY-FINITE-DECISION.md).
At width two, if one unbounded unit's readout has eventual strict sign
and the other reverses forever, the deterministic result makes
the latter bounded. The unbounded group then has one member and
the bounded survivor theorem excludes that event up to a null set.
A dead unit already has constant readout. The growth comparison
(30) uses a **single** locked partner whose $S$ grows against
its entire active residual. It gives no such comparison for two
infinitely reversing units.
