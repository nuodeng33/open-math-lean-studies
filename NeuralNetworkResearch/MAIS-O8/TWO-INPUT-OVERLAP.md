# O8 — convergence with a test on two training inputs

Use [the lagged estimate](LAGGED-DEEP-GAIN.md), with all notation
as there. In particular the $L^2$ training examples have positive
weights, $A=\|a\|\le H$ with $H\ge1$, and the initial and terminal
vertices are included. Set $\gamma=c_0/H^2$ for a small data and
width constant $c_0$. A row is marked if it has a deep gate on
some input with $m_i\le1$. Call $m_i>1$ light. A shared input
means one with at least two active rows.

**Width two.** Consider the following event at a pre-step.

* Exactly one row $l$ is marked. The other row $j$ satisfies
  $|a_j|>2|a_l|$.
* At a training input $v$ one has
  $m_v<0$, $y_v a_l<0$, $z_{lv}>H|a_l|$.
* At a shared light input $i$ one has both
  \[
     y_i a_l z_{li}>m_i/4,\qquad \beta_i z_{li}^2>H^2 m_i .
  \]

Let $X$ be $\sum_i\beta_i[-m_i]_+$ on these pre-steps, zero
elsewhere. There are data constants $c,C>0$ such that
\[
 \eta H^{18}\le c,\quad \eta>0
 \quad\Longrightarrow\quad
 D\le C H^6/\eta+C H^2\sum_{k<n}X_k+\frac{Q}{4B^2}.             \tag{1}
\]
Thus on a tail with this readout bound and step, finite total
$X$ gives convergence to a finite balanced zero-readout endpoint
for the surviving rows. This includes trajectories never meeting
the three tests simultaneously. No raw height bound is needed
even at light inputs. In particular neither very negative margins
nor large changes of the readout Hessian alone violate the test.

**Any fixed finite width.** The conclusion of (1) with $X=0$
also holds under the following sufficient conditions on each
light input $i$ with some unmarked row active. Write $p$ for
the width.

* On every active unmarked row $h$,
  $y_i a_h z_{hi}\le H^2 m_i$.
* On every active marked row $l$ with $y_i a_l z_{li}>m_i/(4p)$,
  require $\beta_i z_{li}^2\le H^2 m_i$. This second test can
  be omitted at a pre-step if there is no marked row $l$ with
  $y_v a_l<0$ and $z_{lv}>H|a_l|$ at any negative margin $v$.

The first test holds automatically when the active readouts
have one sign. There are no conditions at inputs covered only
by marked rows or only by one row. At width two the first test
is entirely removed, as is the second one at comparable readout
magnitudes, using a separate argument for upward excursions.

The earlier [two-survivor theorem](BOUNDED-READOUT-CONVERGENCE.md)
already allows all heights at a sufficiently small step depending
on a prescribed $H$. Here the gain is a **polynomial dependence**
in the specific cases above and a result beyond two survivors.
The step exponents are sufficient only. Width two with the
stronger [discrete curvature bound](WEIGHTED-HEIGHT-DRIFT.md)
allows larger steps for the same $H$.

## 1. The work of the marked rows

At a step put $W=a\cdot g$ and let $P$ be the sum of $\beta_i m_i$
over light inputs with an active unmarked row. At width two
if exactly one row $l$ is marked and $|a_j|\le 2|a_l|$,
call the step comparable and set $P=0$ there. Use this convention
only for the width-two argument. Write $\mathcal P=\sum P$
and $\mathcal V=\sum|\Delta(A^2)|$. At every step
\[
   \sum_{\rm marked}a_l^2\le C e,\qquad
   \sum_h a_h^2 r_h\le C H^2(e+P).                            \tag{2}
\]
Indeed each marked row has a deep residual at least
$\omega_*/(1+\exp(1))$ with $\omega_*=\min_i\omega_i$.
At comparable steps $A^2\le C e$. Otherwise all deep
inputs on the unmarked rows are light.

For $0<\alpha\le1$ we claim
\[
 W\ge P/2-C(H^2+1/\alpha)e-\alpha q-\gamma d-X .                \tag{3}
\]
On comparable steps apply Young directly to $a\cdot g$.
On steps charged by $X$ use the full signed margin sum.
If no marked row has the stated large height of wrong sign
on a negative input, each negative margin costs at most the
contributions of its wrong rows. Marked ones cost in total
at most $H\sum_{\rm marked} a_l^2$ after weighting, and
unmarked ones at most $\gamma d$ by shallowness. This proves
(3) in those cases.

In the remaining case use the full work of the marked rows,
bounded below by $-C e/\alpha-\alpha q$. Unmarked rows lose
at most $\gamma d$ on nonlight inputs. On the light inputs
included in $P$, subtract the positive contributions of the
marked rows. The ones at most $m_i/(4p)$ before weighting cost
at most $P/4$. At width two use $m_i/4$ and at most one such
row instead. The others cost in total at most
\[
     C H\sqrt P\sum_{\rm marked}|a_l|\le P/4+C'H^2 e
\]
by the weighted test and Cauchy–Schwarz. This also handles
the case of no unmarked activity. Thus (3) always holds.
Telescoping $\Delta(A^2)=2\eta W+\eta^2 q$ and bounding its
negative part give
\[
 \mathcal P+\mathcal V/\eta\le
 C(H^2/\eta+(H^2+1/\alpha)D_d+\alpha Q+\gamma D+\sum X).        \tag{4}
\]

## 2. A common displacement estimate

Use the [band construction](WEIGHTED-HEIGHT-DRIFT.md#3-paying-for-upward-changes-of-a-single-readout)
on each row. A band starts at a nonzero pre-step magnitude $M$
and runs through the first exit from the same-sign range
$[M/2,2M]$, or to the horizon. Skip zero pre-steps. Write
$\mathcal M$ for the sum of all starting squares. The
small-functional displacement lemma applied to shallow gates
on each band gives, for $\eta\le\gamma$,
\[
 D\le C\left(H^2(D_d+\mathcal P)+\gamma\mathcal M/\eta\right).  \tag{5}
\]
Indeed the deep contributions cost at most
$B\eta\sum_{\rm band}|a_j| r_j$ in length. Every shallow active
evaluation at its own step is $O(\gamma M)$ at both ends.
Project the net displacement on the signed separator to control
$\eta\sum_{\rm band}|a_j| R_j$, multiply by $2M/\eta$ and use (2).

For the arbitrary-width test,
\[
 \mathcal M\le C\left(H^2+\eta\left(
      Q+D_d+H^2\mathcal P+\gamma D\right)\right).             \tag{6}
\]
Every completed band costs $M^2\le4\eta\sum |a_jg_j|$ since
$|a_{\rm end}-a_{\rm start}|\ge M/2$ on the row and
$|a_j|\ge M/2$ on the pre-steps. There is at most one unfinished
band per row. By the exact squared readout identity,
\[
  \sum_{k,j}|a_jg_j|\le
     2\sum_{k,j}[a_jg_j]_+ + H^2/(2\eta)+\eta Q/2.
\]
Marked rows cost $C(e+q)$ at each step. For each unmarked row
bound the positive part by the positive input contributions.
The nonlight ones cost at most $\gamma d$ in total and the light
ones cost at most $C H^2 P$ by the first test, proving (6).

## 3. Removing the first test at width two

We prove the alternative bound
\[
 \mathcal M\le C\left(H^2+H^2\mathcal V+
      \eta(H^2D+H^2D_d+Q+\mathcal P)\right).                  \tag{7}
\]
As in the cited band proof it suffices to pay for upward exits
of unchanged sign. Indeed a downward exit to a nonzero magnitude
reduces the next starting square by at least a factor four.
A sign change pays $M^2/4$ in its last squared jump and the next
square is at most twice that jump square plus $8M^2$.
The same upper bound on the next square holds on an upward exit.
Restarts after zero cost the intervening squared jump. Summing
over successive starts and absorbing one quarter of $\mathcal M$
therefore costs just $C(H^2+\eta^2Q)$ plus a constant multiple
of the upward starting squares.

Fix a band with an upward exit. If any vector readout jump
has norm at least $M/100$, use $10^4\eta^2\sum q$. Likewise
(7) pays already unless
\[
    \sum_{\rm band}|\Delta(A^2)|<\mu M^2,\qquad
    \eta\sum_{\rm band}d<\mu M^2,\qquad \mu=c_1/H^2
\]
for a small fixed $c_1$. Let $x=|a_j|$ on the tested row and
$v=|a_l|$ on its partner, writing subscript $0$ for the start.
The endpoint $x>2M$ implies $v_0^2\ge(3-\mu)M^2$. Up to the
first crossing of $5M/3$ we have $x<1.68M$ and
$v^2=v_0^2+M^2-x^2+O(\mu M^2)$ with error at most $\mu M^2$.
Thus $v$ is comparable to $v_0$ and has unchanged readout sign
by the jump bound. Across any part of this prefix the changes
of heights on $j,l$ are bounded by $C\mu M,C\mu M^2/v_0$,
respectively, by summing $\|\Delta u_h\|\le B\eta|a_h|R_h$.

Use the rise from the last upward crossing of $4M/3$ before
that first crossing of $5M/3$, starting at the state just
reached. On its pre-steps $x\ge4M/3$, and the squared magnitude
rises in total by at least a fixed multiple of $M^2$.
On steps where $j$ is marked or the step is comparable the
absolute work $|a_jg_j|$ is at most $C(H^2e+q)$. Otherwise
only positive contributions are needed for an upper bound.
Shallow ones cost at most $\gamma d$. Deep ones are light
and cost at most $10P$ unless on some such pre-step $t$
some correct active input satisfies
\[
                  x_t z_{ji,t}>10m_{i,t}>10.                  \tag{8}
\]

In this exceptional case the partner has opposite sign.
For every pre-step $k$ from the start until just before the first
crossing of $1.05M$, $v_k\ge v_t$ by the radial bound. Thus
\[
 m_{i,k}\le m_{i,t}-(x_t-x_k) z_{ji,t}+C\mu M^2<0 .
\]
Indeed $x_k/x_t\le0.7875$ and $C\mu M^2\le C c_1$. Also
$M z_{ji,t}>10/1.68$, so the displacement bound gives
$z_{ji,k}\ge\gamma x_k$ for small $c_0,c_1$. Hence **every**
pre-step of that initial rise has $j$ marked. Pay the starting
square by the increase up to $1.05M$ instead, at cost at most
$C\eta\sum(e+q)$ by the squared readout identity. This avoids
any restriction on the height in (8) or on intervening margin
sign changes. In the absence of (8), use the previous estimates
on the rise to $5M/3$. Bands are disjoint on each row, so summing
proves (7).

## 4. Closing the estimate

Insert (6) or (7) into (5) and then use (4). The resulting
bound is
\[
 D\le C\left(H^4/\eta+(H^4+H^2/\alpha)D_d+
      (H^2\alpha+\gamma)Q+H^2\gamma D+H^2\sum X\right).
\]
All constants here are independent of $c_0,\alpha$ for
sufficiently small $c_0$. Fix $\alpha=c_2/H^2$ and $c_0$
small to absorb the $D$ term and leave coefficient at most
$1/(16B^2)$ on $Q$.
Take $N=\lceil C_0 H^4\rceil$ with $C_0$ large enough in
[the deep-gate estimate](LAGGED-DEEP-GAIN.md). Its step conditions
follow from $\eta H^{18}\le c$ with $c$ sufficiently small after
$C_0,c_0$ are fixed. The $C H^4(Q+D)/N$ term can now be absorbed,
leaving coefficient at most $1/(4B^2)$ on $Q$.

To bound the initial loss uniformly first set aside the initial
run with $q>16B^2 H^2$. Its $D$ costs at most $Q/(16B^2)$,
and it could be the entire segment. On the remainder the loss
at the first vertex is at most $\log 2+H\sqrt q\le C H^2$
by the tangent at that vertex evaluated at zero readout.
Thus $CH^4((\log2-G_{\rm start})/\eta+NH^2)\le C'H^6/\eta$,
which proves (1). The two pieces use disjoint $Q$ charges.

Summing the exact imbalance estimate $\Delta I\le\eta^2(B^2d-q)$
gives
\[
        I_n+\tfrac12\eta^2 Q+\tfrac12 B^2\eta^2 D
           \le I_0+C\eta H^6+C\eta^2 H^2\sum X .
\]
Indeed substitute (1) for $3D/2$ on the right after adding
the two positive terms. Since $I\ge-H^2$, finite total $X$
bounds both sums and all hidden norms. Each surviving row has
a residual sum bounded below on the trajectory. Hence its
readouts are square summable. Apply the
[finite-endpoint proof](AVERAGED-LOSS-WITHOUT-A-CAP.md#5-from-square-sums-to-actual-convergence)
after the last death. This does not decide a strict limiting
probe tie or prove a bound on the readout for arbitrary initial
conditions.

One may replace the factor $2$ in the readout comparison by
any fixed $K\ge2$, changing the constants. If $K$ varies, (3)
and (4) use $H^2+K^2/\alpha$, the second bound in (2) becomes
$C((1+K^2)e+H^2P)$, and (5) acquires $CK^2D_d$.
In (7) use $H^2+K^2$ in place of $H^2$ on $D_d$. Taking
$N=\lceil C_0 H^4 K^2\rceil$ gives the same result with
$\eta H^{18}K^8\le c$ and $C K^2 H^6/\eta$ for the first
term of (1).

## 5. Finite checks

Run `python -B verify_o8_overlap_test.py` for local estimates
on the marked and unmarked work, the initial rise in (8) and
the powers of the step. The rational replay includes 334 pair
examples, 572 wider states and 324 rise checks. Its positive
weights test the work inequalities directly without asserting
that each array occurs on a logistic trajectory. These checks
do not give the uniform
constants in the compactness argument.
