# O8 — growing Gaussian balls and a power bound at width two

Use the original simultaneous update at $L\ge4$ and fixed
$0<\varepsilon\le1$. Take $B=2L+1$ and $v=(0,-1,1)$,
so $\|x_i\|\le B$ and $y_i v\cdot x_i\ge1$. Put
$A=\|a\|$, $U=\|u\|$ (all hidden entries) and
$Z=\max_{ji}[u_j\cdot x_i]_+$. Here the **initial** cap
is on $A^2+U^2$ rather than rectified values.

Fix $0<\gamma<2/(9B)$ and take
\[
             D=\sqrt{\gamma\log(1/\eta)} .                         \tag{1}
\]
At sufficiently small fixed positive step, trajectories of
width two starting in $A_0^2+U_0^2\le D^2$ have one of the
following outcomes up to a null set under any absolutely
continuous initialization.

* At least one death occurs.
* Both units survive, converge geometrically to a balanced
  finite endpoint with zero readouts and have step-scaled
  limiting Gram norm $O_L(\eta D^2)$.
* Both survive and there is an unbounded unit with eventual
  fixed sign.

Only the first bullet can include a death. The threshold
does not require a compactness modulus at the
growing radius. The proof uses a three-dimensional estimate
for each hidden block separately.

## 1. A length estimate with rank in place of gate count

Use the polyhedral setting of
[the coupled drift proof, §1](MULTI-LIVE-BOUNDED-CONVERGENCE.md#1-a-finite-estimate-for-a-polyhedral-function-along-a-discrete-path)
in dimension three. Denote the piecewise-linear function by
$F$, a selected gradient at each pre-step mask by $h_i$ and
the step by $w_i=z_{i+1}-z_i$. Gradients and steps have norm
at most a fixed $B_1\ge1$. Differences of gradients are in
the span of changing normals. Write $S=\sum\|w_i\|$. Suppose
for a common unit vector $e$, $0<\rho\le1$, $0<d\le1$,
\[
  e\cdot w_i\ge\rho\|w_i\|,\qquad
  \|w_i\|\ge d,\qquad \|w_i-h_i\|\le\rho d/8.
\]
With a fixed finite set of normals, the bound is
\[
                F(z_T)-F(z_0)\ge c d S-C d^{-5},                  \tag{2}
\]
where constants depend only on the normals, $B_1,\rho$.

Use induction on the rank $j\le3$ of the normals allowed
to change and, at the same rank, on the number of steps.
Take $c_j=\rho^2(1/4-j/32)$ and target
$c_j d S-C_j$. For rank zero we may take $C_0=0$.
Indeed all gradients agree. More generally let $P$ project
onto the common kernel of the allowed normals. All $P h_i$
are identical. Use the first and last **vertex** masks as
well as pre-step masks in defining variation.
If both endpoints are within $\xi d S$ of this kernel with
$\xi>0$ a sufficiently small fixed constant, then
\[
  \|P(z_T-z_0)\|\ge(\rho-2\xi)S,\quad
  \|P(z_T-z_0)/T-P h_0\|\le\rho d/8 .
\]
The conclusion for a nonempty path follows by taking the
product of $P h_0$ with the projected displacement, using
$S/T\ge d$, and subtracting at most $2B_1\xi d S$ for the
two endpoint errors. For example choose $\xi$ so
$2\xi\le\rho/8$ and $2B_1\xi\le\rho^2/8$.
This also proves the rank zero assertion. Empty paths need
no argument.

For positive rank put $\alpha=\alpha_0 d$, where
$\alpha_0\le1/4$ is a sufficiently small fixed constant.
On a path with $S\ge4B_1/\alpha$ take initial and terminal
pieces each of length (sum of step norms) in
$[\alpha S/2,\alpha S]$ by first passage. If the changing
normals on **each** piece span the allowed space, the endpoints
are within $\xi d S$ of its common kernel. In fact each form
that changes on an end piece vanishes somewhere on its
polygonal path, so its absolute endpoint value is at most
its norm times $\alpha S$. Use the maximum projection
constant over the finitely many subsets of the fixed normals
as in the coupled drift proof. This determines $\alpha_0$.
Otherwise one piece has rank less than $j$. It supplies gain
at least $c_j d$ times its length when
\[
             S\ge \frac{2 C_{j-1}}{(c_{j-1}-c_j)d\alpha}.
\]
Apply the shorter-path induction to the remainder. Below
either size threshold the Lipschitz bound $B_1 S$ suffices
on taking $C_j$ equal to $B_1+1$ times the maximum of
the two thresholds. These constants are increasing and
$C_j=O(d^{1-2j})$ for $j=1,2,3$. This proves (2).
The two ends need not see the same individual gates.

## 2. A finite block inside a rectangle

Consider a convex rectangle $A\le H_a$, $U\le H_u$, with
$H_a,H_u\le H$, $H\ge1$, on every vertex of the block.
Write $\omega_*$ for the minimum training weight and set
\[
      b=\frac{\omega_*}{1+\exp(B H_a H_u)},\qquad
      d=b/4,\qquad T=\lceil C_1 d^{-7}\rceil .                    \tag{3}
\]
Assume both units are live at every pre-step. With constants
depending only on the data, $C_1$ large and $c_1$ small,
\[
 \eta(1+H^2)\le c_1 d^9\quad\Longrightarrow\quad
      G_T-G_0\ge k\eta T d^2 M_0^2,\qquad
               \max_{i\le T}M_i\le2M_0,                          \tag{4}
\]
where $G$ is improvement over loss $\log2$, $g$ is its
readout gradient and $M^2=A^2+\|g\|^2$.

Indeed $\|D_i\|\le B M_i$ for the full update direction.
$M$ and all directions with prescribed hidden masks are
$C(1+H^2)$-Lipschitz, using actual ReLUs for logits and $g$,
by [the joint proof, §2](MULTI-LIVE-BOUNDED-CONVERGENCE.md#2-a-common-direction-for-the-coupled-network-on-a-short-block).
Thus the $M$ bound follows by iteration. With $M_0>0$,
every actual derivative on segments differs from the
corresponding frozen derivative by at most
$\epsilon d^2 M_0$ for any fixed small $\epsilon>0$ upon
decreasing $c_1$ after fixing $C_1$. This follows from total
displacement at most $2B\eta T M_0$. A zero $M_0$ is stationary.
Freeze $g_0$, $a_0$ and all residuals $\beta_{i,0}$ in the
linear plus ReLU function as there. Integration over the
actual steps changes the gain from the frozen gain by at most
$2B\epsilon\eta T d^2 M_0^2$. The frozen linear readout
part gives at least
$\eta T(\|g_0\|^2-\epsilon d^2 M_0^2)$.

On a row with $a_*:=|a_{j,0}|\ge\kappa d M_0$, where
$\kappa>0$ is a small fixed constant, apply (2) to
\[
 z_i=u_{j,i}/(\eta a_*),\qquad
 F(z)=\operatorname{sgn}(a_{j,0})
                    \sum_l y_l\beta_{l,0}[x_l\cdot z]_+ .
\]
Here $i$ indexes time. The normalized step is
$(a_{j,i}/a_*)\sum_{\rm active}y_l\beta_{l,i}x_l$.
The readout has the starting sign and magnitude between
$a_*/2$ and $2a_*$ by the displacement bound with $c_1$
small enough. Its normalized step has projection at least
$b/(2\sqrt2)$ on $\operatorname{sgn}(a_{j,0})v/\sqrt2$
and projection at least $\rho=1/(\sqrt2 B)$ times its norm.
The frozen gradient error is at most $\epsilon d/\kappa$.
Take $B_1=2B$ and $\epsilon\le\kappa\rho/8$.
Since $S\ge dT$, (2) gives gain at least $k_0 d^2 T$ by
choosing $C_1$ sufficiently large. Multiply by $\eta a_*^2$
for the unscaled frozen gain.

For a smaller row $|a_{j,i}|\le2\kappa d M_0$, so its
absolute frozen change costs at most
$2B^2\kappa^2\eta T d^2 M_0^2$ by Lipschitz continuity.
The two small rows together omit at most
$2\kappa^2 d^2 M_0^2$ from the readout square. First fix
$C_1$ and $k_0$ using (2), then $\kappa$, then $\epsilon$
small enough to absorb all errors, finally $c_1$.
This proves (4). No lower bound on a nonzero activation
height was used.

## 3. Reaching the ball at a fixed step

Write $r=A_0/D\in[0,1]$ and take $h=\max(r,1/4)$.
For a small fixed $\lambda>0$ define
\[
  a=h+\lambda,\qquad
  u=\sqrt{1-2r^2+(h+2\lambda)^2+\lambda},\qquad
  H_a=(a+\lambda/2)D,\quad H_u=(u+\lambda/2)D .
\]
At $\lambda=0$ the product $h\sqrt{1-2r^2+h^2}$
is at most $1/2$: use $r\sqrt{1-r^2}$ for $r\ge1/4$
and $\sqrt{17}/16$ otherwise. By uniform continuity
choose $\lambda\in(0,1/16)$ so that for all $r$
\[
                9B\gamma (a+\lambda/2)(u+\lambda/2)<1           \tag{5}
\]
with a fixed strict gap. Hence (4) applies with $H=2D$
at all sufficiently small steps, since $d$ in (3) is
bounded below by $(\omega_*/8)\exp(-B H_a H_u)$ and the
logarithmic factor in $1+H^2$ fits the strict power gap.

Consider paths on which neither unit dies. Stop on first
reaching $A\ge aD$ or $U\ge uD$. Initially both inequalities
are strict in the other direction, using
$U_0^2\le(1-r^2)D^2$. Overshoot is $O_L(\eta D)$ by the
update, so both rectangle bounds hold including the stopping
point. On any prefix up to this point, including arbitrary
finite horizons if there is no stop, (4) on consecutive
complete blocks gives
\[
      \sum_{i<n}\eta A_i^2
         \le C(1+D^2)d^{-2}+4\eta D^2 T .
\]
Indeed the range of $G$ in the rectangle is $O_L(1+D^2)$
and the final remainder has fewer than $T$ steps.
The exact imbalance identity therefore gives
\[
         U_n^2-A_n^2\le U_0^2-A_0^2+
             C\big(\eta(1+D^2)d^{-2}+\eta^2 D^2 T\big)
                  \le (1-2r^2)D^2+o(1).
\]
The error tends to zero uniformly by (3) and (5).
Since $A_n\le H_a$, the bound rules out reaching $U\ge uD$.
Thus a stop is a strict increase to $A\ge aD$, with
$Z\le 8B A$ and $A\ge D/4$. Apply
[the large-record escape argument](INITIAL-CAP-WIDTH-TWO.md#1-a-forced-escape-alternative-at-any-positive-diversity)
at fixed comparison constant $8B$. Its threshold on $A$
is fixed while $D\to\infty$. This yields an unbounded unit
of eventually fixed sign. If there is no stop the geometric
conclusion follows from (4) at **every** starting time by
[the loss-tail proof](MULTI-LIVE-BOUNDED-CONVERGENCE.md#3-geometric-convergence-and-the-probe).
For the limiting Gram matrix $Q$,
$\|Q\|\le\eta B^2 U_*^2/4=O_L(\eta D^2)$.
This proves the alternatives stated at the start.

## 4. Consequence for the actual Gaussian law

Restrict now to the following three alternative data ranges:
\[
 (L,\varepsilon)\in \{4\}\times(0,28/55)
  \ \cup\ \{5\}\times(0,110/239)
  \ \cup\ \{6\}\times(0,16/37).
\]
Let $V_n$ be the strict positive probe indicator. On the ball
in (1), $V_n$ is almost surely eventually constant. Indeed a
death or the escape alternative is covered by
[the width-two argument, §§2–3](INITIAL-CAP-WIDTH-TWO.md#2-an-initial-cap-limit).
In the convergent case $\|Q\|\le\min(1/2,\theta_0)$ at
small enough step, with $\theta_0$ the fixed combined
positive-overlap cutoff.
Use the [positive-overlap proof](NEARLY-SINGULAR-PAIR.md)
and the [disjoint proof](DISJOINT-PAIR-SCALES.md) with fixed
cutoffs. Thus surviving convergent pairs have verdict zero
up to a null set, since the frozen offset vanishes at width
two. Only finitely many step bounds at **fixed** spectral
cutoffs have been combined.

For the original independent Gaussian law of scale $\sigma>0$
let $P_S$ denote the sum of all positive finite stopping
probabilities [defined here](INITIAL-CAP-WIDTH-TWO.md#3-probability-by-finite-stopping-events)
without any restriction on initial radius. It depends on the
actual step. For $q_\eta(n)=\Pr(V_n=1)$ one has
\[
 \begin{split}
 P_S&\le\liminf_n q_\eta(n)\le\limsup_n q_\eta(n)\le P_S+E,\\
 \Pr(V_n\text{ fails to stabilize})&\le E,\qquad
 E=e^{-x}(1+x+x^2/2+x^3/6),\qquad
 x=\frac{\gamma\log(1/\eta)}{2\sigma^2}.
 \end{split}                                                     \tag{6}
\]
The finite stopping rule is correct whenever it fires. On the
ball its positive event agrees almost surely with eventual
positive verdict by the alternatives and the same proof of
the stopping formula. The remaining mass is bounded by the
eight-dimensional Gaussian norm tail outside the ball,
which gives (6). The same upper error can use the smaller
mass of paths that never stop and never enter this ball with
both units live, by absolute continuity at each finite reset.

In particular for **every** fixed
\[
                     0<p<\frac1{9(2L+1)\sigma^2}
\]
the oscillation, the probability of failure to stabilize and
the upper-limit gap to $P_S$ are all $O(\eta^p)$ as
$\eta\downarrow0$. Choose $2p\sigma^2<\gamma<2/(9B)$
before decreasing the step to absorb the cubic logarithm.
This improves the previous vanishing-oscillation statement.
It gives neither a zero error at a fixed step nor a time
tail for the stopping series. The sufficient range of steps
in (6) remains nonconstructive.

A separate pathwise consequence holds under a common random
initialization. For **any one prescribed countable sequence**
of positive steps tending to zero, almost surely all sufficiently
late members give eventual stabilization in training time.
Indeed take the union of the countably many exceptional null
sets for the respective balls. Every finite initial vector
belongs to all sufficiently late balls by (1). No summability
of the steps is needed. The index after which this holds can
depend on the initialization. This does not give a deterministic
step below which each fixed step has almost-sure stabilization.

## 5. Checks

An independent AI review checked the rank estimate, block
exponents, exit argument and probability quantifiers.
Run `python -B verify_o8_growing_balls.py`. The finite
arithmetic checks cover 72 rank thresholds, 2,052 choices
of rectangle and the polynomial in the Gaussian norm tail.
They do not verify the trajectory or probability theorems
by simulation.
