# O8 — weighted heights and the actual readout Hessian

Use the simultaneous logistic iteration at width two, $L\ge4$,
$0<\varepsilon\le1$, allowing arbitrary changes of training
masks, readout sign changes, zeros and deaths. Put
\[
 \begin{gathered}
 A=\|a\|,\quad U_{ji}=u_j\cdot x_i,\quad z_{ji}=[U_{ji}]_+,
 \quad z_i=(z_{1i},z_{2i}),\quad m_i=y_i a\cdot z_i,\\
 \beta_i=\omega_i/(1+e^{m_i}),\quad
 \chi_i=\beta_i(1-\beta_i/\omega_i),\qquad
 R_j=\sum_{i:z_{ji}>0}\beta_i,\quad
 h_j=\sum_{i:z_{ji}>0}y_i\beta_i x_i,\\
 g=\sum_i y_i\beta_i z_i,\qquad
 \Delta a=\eta g,\qquad\Delta u_j=\eta a_j h_j .
 \end{gathered}
\]
The data have $B=2L+1$, $\|x_i\|\le B$,
$1\le y_i(0,-1,1)\cdot x_i$ and $\omega_*=\min_i\omega_i>0$.
Write $G$ for $\log 2$ minus training loss. On a finite
segment of $n$ steps use
\[
 \begin{gathered}
 q=\|g\|^2,\quad d=\sum_j a_j^2R_j,\quad
        Q=\sum_{k<n}q_k,\qquad D=\sum_{k<n}d_k,\\
 I=\sum_j\|u_j\|^2-A^2,\qquad
 S_k=\|\Delta a_k\|^2+\sum_j\|\Delta u_{j,k}\|^2 .
 \end{gathered}
\]
All cap tests include the last vertex. No raw activation
bound or bound on negative gate depths is assumed.

**Theorem.** There are data constants $c,C>0$ such that
the following two estimates hold, for $H\ge1$ and
$A\le H$ throughout.

* If $\sqrt{\beta_i}\|z_i\|\le H$ on every input at
  every vertex, then
  \[
       0<\eta H^8\le c\quad\Longrightarrow\quad
             \eta Q\le C H^2,\qquad \eta D\le C H^6 .         \tag{1}
  \]
* If only the actual readout Hessian satisfies
  $\|\sum_i\chi_i z_i z_i^\top\|_{\rm op}\le H^2$
  at every vertex, then
  \[
       0<\eta H^9\le c\quad\Longrightarrow\quad
                    I_n+\tfrac14\sum_{k<n} S_k
                              \le I_0+C\eta H^6 .              \tag{2}
  \]
  This is a condition on the discrete trajectory. No
  Hessian bound along the intervening segments is imposed.

On an infinite tail meeting either test, the surviving
rows converge to finite balanced zero-readout endpoints.
The [raw-height cap](QUADRATIC-CAP-DRIFT.md) still allows
a larger step for the same $H$. Here very large activations
are allowed when the corresponding residuals are small,
and the second test also permits very negative saturated
margins. For instance at a state with arbitrarily large
positive activations confined to one label and a bounded
correct readout separated from zero, the raw-height
bound can fail by an arbitrary factor while the weighted
heights tend to zero.

## 1. Steps on which the secant curvature is controlled

Use the Hessian test with $H$ in this section.
It is equivalent up to data constants to the pointwise
bounds $\sqrt{\chi_i}\|z_i\|\le H$ by positivity of
the summands and the finite number of inputs. We use
the pointwise form, which also follows from the first
hypothesis. Throughout take $\eta H^2$ sufficiently small.

Fix $K$ sufficiently large depending only on the data.
Call an update unsafe if some input satisfies
\[
                 \|z_i\|>K H,\qquad m_i m_i'\le0 ,            \tag{3}
\]
with the activation vector evaluated **before** that
step. All other updates are safe. We always have
$\|z_i'-z_i\|\le B^2\eta H$. Thus at an unsafe input
both endpoint norms are above $KH/2$. For sufficiently
large $K$ both margins have absolute value greater than
two by the curvature bound. In particular they have
opposite strict signs. Under the weighted-height test
every update is safe, since on an input with a nonpositive
margin $\beta_i\ge\omega_*/2$.

On each safe step the maximum $\bar\chi_i$ of the scalar
logistic curvature on the interval of the two margins
satisfies
\[
                          \sqrt{\bar\chi_i}\|z_i\|\le C H .
\]
Indeed either the old norm is at most $KH$, or the two
margins have the same sign, so the maximum is attained
at one of the endpoints. Use the gate increment bound.
Consequently
\[
 \begin{split}
 |\sqrt{\beta_i'}-\sqrt{\beta_i}|
                        &\le C\eta H(\sqrt q+\sqrt d),\\
 (G'-G)/\eta &\ge q+\eta^{-1}\sum_j W_j-C\eta H^2(q+d),\\
 W_j&=a_j\sum_i y_i\beta_i(z_{ji}'-z_{ji}),\qquad
                         |W_j|\le C\eta a_j^2 R_j .            \tag{4}
 \end{split}
\]
For the first inequality use
$|(\sqrt\beta)'(m)|\le\sqrt{\chi(m)}/2$ and
\[
 m_i'-m_i=y_i(\eta g\cdot z_i+a'\cdot(z_i'-z_i)),
       \qquad \|z_i'-z_i\|\le C\eta\sqrt d .
\]
For the second, Taylor expand the scalar losses in
the true margin increments. The quadratic costs sum
to at most $C\eta^2 H^2(q+d)$ by the same product
bound. Replacing $a'$ by $a$ in the linear term costs
at most $C\eta^2\sqrt q\sqrt d$. No rectifier is
differentiated at a switch.

We first treat a segment consisting entirely of safe
steps. We will prove on every such segment starting
with $\|g_0\|\le C_0 H$ that
\[
    \eta H^8\le c \quad\Longrightarrow\quad
              Q\le C H^2/\eta,\qquad D\le C H^6/\eta.         \tag{5}
\]
Here $C_0$ is any fixed data constant, and the constants
in (5) may depend on it. Under the weighted-height
hypothesis $\|g_0\|\le\sum_i\sqrt{\beta_i}H\le C H$
automatically. The starting-gradient condition will
be used only to bound the initial loss.

## 2. Positive light work and aggregate radial variation

For $0<\gamma\le1$, call an active gate deep if
$z_{ji}\ge\gamma |a_j|$ and shallow otherwise. Put
\[
       r_j^d=\sum_{i\ {\rm deep\ on}\ j}\beta_i,\qquad
       e_d=\sum_j a_j^2(r_j^d)^2,\qquad D_d=\sum_k e_{d,k}.
\]
Call an input light when $m_i>1$ and put
$P=\sum_{i\ {\rm light}}\beta_i m_i$ at one step,
$\mathcal P=\sum_k P_k$. A row is marked at a step
if it has a deep nonlight gate. On such a row
$a_j^2\le C e_d$, $|a_jg_j|\le C(e_d+q)$.
On every light input
\[
               \sqrt{\beta_i}\|z_i\|\le\sqrt2 H               \tag{6}
\]
because $1-\beta_i/\omega_i\ge1/2$ there.

We claim
\[
                   a\cdot g\ge P/2-C(H^2e_d+q+\gamma d).
\]
From unmarked rows the nonlight terms cost at most
$\gamma d$, since their active gates there are shallow.
Their light terms sum to $P$ less the contributions
of the marked rows on those inputs. For any marked
row $l$ the latter contribution in absolute value
is at most $C H |a_l|\sqrt P$, by (6), Cauchy–Schwarz
and $m_i>1$. Sum and use Young's inequality. Finally
include the marked rows' full signed work, bounded
below by $-C(e_d+q)$. This proves the claim without
any bound on heights of marked nonlight gates.

Let $\mathcal V=\sum_k|\Delta A_k^2|$ denote total
variation of the squared readout norm. Using
$\Delta(A^2)=2\eta a\cdot g+\eta^2q$, telescope the
claim and bound the negative part separately. We get
\[
       \mathcal P+\mathcal V/\eta
              \le C(H^2/\eta+H^2 D_d+Q+\gamma D).             \tag{7}
\]
All constants through (7) are independent of $\gamma$.

## 3. Paying for upward changes of a single readout

The original [band displacement argument](QUARTIC-READOUT-DRIFT.md#2-using-all-deep-gates)
applied at $\eta\le\gamma$ gives
\[
       D\le C\left(\sum_{k,j}a_j^2r_j^d+
                      \frac\gamma\eta\sum_{\rm bands} M^2\right). \tag{8}
\]
For each row start a band at the next unused nonzero
pre-step with magnitude $M$ and stop at the first
state outside the same-sign range $[M/2,2M]$ or
the horizon. The exit step belongs to the band.
Zero pre-steps cost nothing in $D$. To recall the
proof, use the small-functional displacement estimate
on the shallow active gates, whose signed evaluations
at both ends of each update are $O(\gamma M)$.
The other increments have total length at most
$B\sum_{\rm band}\eta |a_j|r_j^d$. The signed separator
bounds $\sum_{\rm band}\eta |a_j|R_j$ by a constant
times net displacement. Multiply by $2M/\eta$.

Here the total absolute variation of each squared
readout separately may be difficult to control.
We prove instead
\[
      \sum_{\rm bands} M^2
          \le C\big(H^2+\mathcal V+
                         \eta(Q+D+D_d+H^2\mathcal P)\big).      \tag{9}
\]

First consider a completed upward exit on row $j$
with unchanged sign. We can charge its starting
square $M^2$ to the sum of squared jumps on the band
if any vector readout jump has size at least $M/100$.
Otherwise all jumps are smaller, and we can also
suppose, with $\mu>0$ a sufficiently small fixed
data constant, that
\[
       \sum_{\rm band}|\Delta(A^2)|<\mu M^2,\qquad
                     \eta\sum_{\rm band}d<\mu M^2 .            \tag{10}
\]
If either fails, its cost in (9) already suffices.

Write $x=|a_j|$, $v=|a_l|$ for $l=3-j$, and use
subscript zero for the start of this band. Through
the first crossing of $5M/3$ in $x$, the partner
has constant sign and magnitude comparable to $v_0$.
Indeed $x_0=M$ and the exit with $x>2M$ gives
$v_0^2\ge(3-\mu)M^2$ by (10).
Up to and including the crossing, $x\le(5/3+1/100)M$,
so $v^2\ge v_0^2-( (5/3+1/100)^2-1+\mu)M^2$,
a fixed positive fraction of $v_0^2$. Also
$v^2\le v_0^2+(1+\mu)M^2$. The jump bound excludes
a sign change. Moreover $v\le v_0$ whenever
$x\ge4M/3$ on this prefix. Thus every activation
height at row $j$ changes by at most $C\mu M$
and at row $l$ by at most $C\mu M^2/v_0$, from
the start through any part of the prefix, by (10)
and $\|\Delta u_h\|\le B\eta |a_h|R_h$.

Take the steps from the last upward crossing of
$4M/3$ before the first crossing of $5M/3$ up to
that latter crossing. Use as first pre-step the
state just reached at $4M/3$. These steps have
$x\ge4M/3$ and total increase of $x^2$ at least
$c M^2$. On an unmarked row at a pre-step of this
part we need to bound only the contributions with
$y_i a_j>0$. Shallow ones cost at most $\gamma d$
in $a_jg_j$. The deep ones are light. If
$z_{ji}\le2KH$ they cost at most $C H^2 P$ in total.

If $z_{ji}>2KH$, this height has stayed above $KH$
since the start of the band by the displacement
bound. This input has positive margin at the pre-step,
hence it had positive margin at the start since every
intervening update was safe. When the partner has
the same sign the present margin is at least $xz_{ji}$.
With opposite signs use the initial inequality
$M z_{ji,0}\ge v_0 z_{li,0}$ and $v\le v_0$ to get
\[
           m_i=x z_{ji}-v z_{li}
              \ge (x-M)z_{ji}-C\mu M^2
              \ge c' x z_{ji} .
\]
Take $\mu$ sufficiently small after fixing $K$.
Thus even the contribution of these arbitrarily
large heights is bounded by $C P$. On a marked
row use $|a_jg_j|\le C(e_d+q)$ directly. Summing
$\Delta(x^2)=2\eta a_jg_j+\eta^2 g_j^2$
through the specified rise pays the starting square
by the charges of (9).

To count the other bands, write the successive
starting magnitudes on one row as $M_1,M_2,\ldots$.
On an unchanged-sign downward exit with a nonzero
endpoint, the next square is at most $M_i^2/4$.
On a sign change or upward exit it is at most
$2(2M_i)^2+2\eta^2 g_{j,\rm last}^2$ by the last step.
A sign change separately pays $M_i^2$ by four times
its last squared jump. If the endpoint is zero,
a later restart from a zero pre-step costs the
corresponding squared jump. These give
\[
 \sum_i M_i^2\le H^2+\tfrac14\sum_i M_i^2+
     C\sum_{\rm upward\ exits}M_i^2+C\eta^2\sum_k q_k .
\]
The two rows use the charges with bounded multiplicity.
This proves (9).

On unmarked rows every deep term in (8) is light and
costs at most $H^2P$ in total per row and step.
On marked rows pay directly by $C e_d$. Combine
(7)–(9) to obtain, for $\gamma=c_4 H^{-2}$ with
$c_4$ sufficiently small,
\[
                    D\le C_4(H^4/\eta+H^4(Q+D_d)).           \tag{11}
\]
Indeed the terms to absorb are at most
$C(\gamma+H^2\gamma)D$ with constants independent
of $\gamma$. This argument uses width two in (10)
to control the other readout over an upward crossing.

## 4. Allowing a small additive error in the arc argument

We use [the long-path lemma](RESIDUAL-SCALE-DRIFT.md#1-a-long-path-lemma-with-bounded-endpoint-masses)
in a slightly extended form. Fix a row sign $s$,
positive weights $b_i$ with $\sum_i b_i\le1$ and a
path $w_0,\ldots,w_T$ with actual masks
$\mathcal A_k=\{i:x_i\cdot w_k>0\}$. Write
\[
 r_k=\sum_{i\in\mathcal A_k} b_i,\quad
 S=\sum_{k<T}r_k,\quad F(w)=\sum_i s y_i b_i[x_i\cdot w]_+ .
\]
For a fixed $K_1$ take $r_0,r_T\le K_1 S/T$ and assume
\[
 w_{k+1}-w_k=
        \sum_{i\in\mathcal A_k}s y_i b_i(1+\epsilon_{ik})x_i
                                  +e_k,\qquad
                       \sum_{k<T}\|e_k\|\le1 .
\]
For $\max|\epsilon_{ik}|$ sufficiently small and
$S\ge S_0$ sufficiently large depending only on the
data and $K_1$, one still has
\[
                         F(w_T)-F(w_0)\ge S^2/(4T).           \tag{12}
\]

Here are details of the modification. In the contradiction
sequence $S\to\infty$, $\max|\epsilon_{ik}|\to0$, interpolate
the normalized displacements after subtracting the errors.
Use $(w_k-w_0-\sum_{l<k}e_l)/S$ and cells of length
$r_k/S$. Empty cells cause no jump of this adjusted
path. Its speed is bounded and the original normalized
vertices differ by at most $1/S$. Thus the same limits
of the active densities
$\mathbf1_{i\in\mathcal A_k} b_i/r_k$ give the velocity
of the limiting curve, with separator projection at
least one. On compact subintervals where a limiting
shifted evaluation has strict sign, the original
pre-step signs agree for large indices, including
when the initial scaled evaluation tends to either
infinity. All level-set and density comparisons of
the cited proof are unchanged.

Specifically, above the scale $S/T$ the inputs of each
comparable-weight class are eventually off at both
original endpoints. Descending over the classes, a
positive limiting evaluation in such a class would
give strictly positive derivative of its signed
rectified sum almost everywhere on the union of its
positive regions, zero elsewhere, contradicting the
zero endpoints. At the mean scale the common density
on that positive union has integral at most one since
the pre-limit ratio $(S/T)/r_k$ has integral at most
one on nonempty cells. The smaller weights have zero
total limiting density. Orthogonality at ties and the
separator therefore give limiting gain at least $1/2$
in units of $S^2/T$ by the same Cauchy–Schwarz argument.
In the endpoint comparison take the original evaluations.
The higher classes give exactly zero, and on classes
at or below the mean the $1/S$ displacement discrepancy
vanishes after normalization. This proves (12).

## 5. Gain on a safe segment

Take a large integer $N$ and suppose
\[
                  \eta H^2 N^{3/2}\le c_5,\qquad
                  \eta N\le c_5\gamma .                      \tag{13}
\]
We prove, with data constants,
\[
         (G_n-G_0)/\eta\ge
                    c_6(Q+D_d)-C_6(D/N+N H^2).               \tag{14}
\]
Use the [repeated-mask median cuts](RESIDUAL-SCALE-DRIFT.md#2-choosing-the-endpoints-by-a-repeated-mask)
separately for each row on bins of $N$ steps. Thus each
kept interval has length $c N\le T\le2N$ and each
endpoint mask occurs at least $c T$ times among its
pre-steps. The $O(N)$ uncovered steps per row cost
$O(N H^2)$ for the hidden gain divided by $\eta$ and
for the desired deep sums, by (4).

Choose a fixed large $C_7$. Discard intervals with
$Q_I=\sum_{k\in I}q_k>C_7 T H^2$, paying for their
possible hidden losses and deep sums by $C Q_I/C_7$.
Let $M=\max_{k\in I}|a_{j,k}|$ on the tested row,
using pre-steps. Zero $M$ costs nothing. If the pre-step
readouts differ by more than a fixed $\epsilon M$, the
same costs are at most
$C_\epsilon\eta^2 T^2 Q_I$ by Cauchy–Schwarz.
Use $\epsilon$ small enough for (12). On all remaining
intervals the sign is fixed at $s$ and $|a_j|\ge M/2$.

Use times $0,\ldots,T$ locally and let $b_i$ be the
mean of $\beta_{i,k}$ over **active pre-steps of this
row on input $i$**, choosing $\beta_{i,0}$ for a gate
never active there. All $b_i\le\omega_i$ and are positive.
With $r_k,S$ from §4,
\[
              S=\sum_{k<T}R_{j,k},\qquad
                  r_0,r_T\le C S/T .                        \tag{15}
\]
The first identity is by the choice of weights and the
second uses the mask counts. In particular a gate active
only at the final vertex is impossible on such an interval.

By (4), $Q_I\le C_7 T H^2$ and Cauchy–Schwarz, on this
interval
\[
      |\sqrt{\beta_{i,k}}-\sqrt{b_i}|
          \le C_{7}'\eta H^2 T\le \kappa/\sqrt T              \tag{16}
\]
where $\kappa$ can be made arbitrarily small after
$C_7$ is fixed by the choice of $c_5$. Indeed
$\sqrt{b_i}$ is between the extreme square roots.
Thus for any fixed small $\epsilon>0$,
\[
                    |\beta_{i,k}-b_i|
                        \le\epsilon b_i+C_\epsilon\kappa^2/T .
\]
With $w_k=u_{j,k}/(\eta M)$ the steps satisfy the
hypotheses of §4. To see this, split each residual
difference into a part of magnitude at most
$\epsilon b_i$ and the remaining error. On multiplication
by $|a_j|/M$ the relative perturbation from one is
at most $3\epsilon$. The remaining vector errors have
total length at most $C_\epsilon'\kappa^2\le1$.
First fix $\epsilon$ small enough for the fixed endpoint
ratio in (15), then choose $\kappa$ sufficiently small.

### Actual hidden gain

Let $Z_i(w)=[x_i\cdot w]_+$ and
$B_{ik}=(|a_{j,k}|/M)\beta_{i,k}$. The scaled gain is
\[
    \frac1{\eta M^2}\sum_{k<T}W_{j,k}
               =\sum_{k<T,i}s y_i B_{ik}
                                (Z_i(w_{k+1})-Z_i(w_k)).
\]
We compare it to $(|a_{j,0}|/M)(F(w_T)-F(w_0))$.
For any fixed $\mu>0$, by decreasing $c_5$ the absolute
error is at most
\[
            \mu\frac{S^2+S}{T}
                   +C_\mu\frac{\eta^2T^2}{M^2}Q_I .          \tag{17}
\]
Indeed the path length in $w$ is at most $BS$.
The error of freezing at $B_{i0}$ instead of the
chosen coefficients is bounded by
\[
 C S\sum_{i\in\mathcal A_0\cup\mathcal A_T}|\beta_{i,0}-b_i|
       \le C S\big(\kappa\sqrt{S}+\kappa^2\big)/T
\]
by (15)–(16), using the finite input count. The other
error, by summation by parts, is the sum for $1\le k<T$
of
\[
   \sum_i s y_i(B_{ik}-B_{i,k-1})(Z_i(w_T)-Z_i(w_k)).
\]
Only $i\in\mathcal A_k\cup\mathcal A_T$ contribute.
Using (4) and (16),
\[
 |B_{ik}-B_{i,k-1}|
 \le C\eta H(\sqrt{q_{k-1}}+\sqrt{d_{k-1}})
                     (\sqrt{b_i}+\kappa/\sqrt T)
                  +\eta |g_{j,k-1}|\beta_{i,k-1}/M .
\]
On these unions the sum over $(i,k)$ of
$(\sqrt{b_i}+\kappa/\sqrt T)^2$ is $O(S+\kappa^2)$
by (15). Use the gate difference bound $C S$ and
Cauchy–Schwarz to pay the first term by
$C_7''\eta H^2 S\sqrt{T(S+\kappa^2)}$.
By (13) this fits the first term of (17) after
shrinking $c_5$. The last term, using just the sum
of the weights at most one, costs
$C\eta S\sqrt{T Q_I}/M$. Apply Young to obtain (17).

### Summing the intervals

Every input deep at one of the pre-steps stays active
through the interval by $|\Delta U_{ji}|\le B^2\eta M$
and (13). Such inputs have total reference mass at
most $S/T$. Hence their actual mass at every pre-step
is at most $C(S+1)/T$ by (16). Since the sum of the
actual deep masses is at most $S$, their contribution
to $D_d$ on this row is at most $C M^2(S^2+S)/T$.

For $S\ge S_0$ take $S_0\ge1$ in (12). Its positive
gain absorbs (17)'s first term for sufficiently small
$\mu$ and supplies a fixed fraction of this deep charge.
For $S<S_0$, use
$|F(w_T)-F(w_0)|\le C(r_0+r_T) S\le C S^2/T$
by (15). The negative gain and desired deep charge
apart from the readout error then cost at most
\[
       C M^2 S/T\le (C'/N)\sum_{k<T}a_{j,k}^2 R_{j,k}.
\]
Sum over intervals of each row with overlap at most
two for $Q_I$, take $C_7$ large and $c_5$ sufficiently
small for the discard and readout errors. Use the
second line of (4) and absorb $C\eta H^2D$ into the
$D/N$ allowance by (13). This proves (14).

Choose $\gamma=c_4 H^{-2}$ as in (11), then
$N=\lceil C_8 H^4\rceil$ with $C_8$ sufficiently large
to absorb the $Q+D_d$ coefficient from $C_6 D/N$
using (11). Taking $\eta H^8$ sufficiently small
ensures (13) and $\eta\le\gamma$. The constants
$c_6,C_6$ were independent of $C_8$. At the start
$\log 2-G_0\le\log 2+H\|g_0\|$ by the tangent to the
convex loss as a function of the readout, evaluated
at zero. Thus $G_n-G_0\le C H^2$ under the starting
condition of (5). We obtain $Q+D_d\le C H^2/\eta$,
and (11) now proves (5) and in particular (1).

## 6. An unsafe crossing forces a large negative imbalance cost

We now work under the actual Hessian hypothesis with
$\eta H^9$ sufficiently small. Write $w=\|g\|$ in
this section. On every safe step
\[
                 (w')^2\le w^2+C_9\eta(H^4+H w) .             \tag{18}
\]
Indeed write $\widehat\chi_i$ for the integrated scalar
curvature on the interval of margins, so
$\beta_i'-\beta_i=-\widehat\chi_i(m_i'-m_i)$.
Then
\[
 g'=(\mathrm{Id}-\eta C_k)g+e_k,\qquad
 C_k=\sum_i\widehat\chi_i z_i z_i^\top,\qquad
 e_k=\sum_i y_i\beta_i'(z_i'-z_i)
       -\sum_i\widehat\chi_i z_i\big(a'\cdot(z_i'-z_i)\big).
\]
By §1, $C_k$ is positive semidefinite with norm
$O(H^2)$, and $\|e_k\|\le C\eta H^3$. For
$x=(\mathrm{Id}-\eta C_k)g$ we have
$\|x\|^2\le w^2-\eta g^\top C_k g$ and
$x^\top C_k x\le g^\top C_k g$. The scalar product
of $x$ with the first sum in $e_k$ costs $C\eta H w$.
For the second sum Cauchy–Schwarz gives the bound
\[
    (x^\top C_k x)^{1/2}
        \left(\sum_i\widehat\chi_i|a'\cdot(z_i'-z_i)|^2\right)^{1/2}
                    \le C\eta H^2(g^\top C_k g)^{1/2}.
\]
Use Young's inequality against the negative term in
$\|x\|^2$ and $\|e_k\|^2\le C\eta^2 H^6\le C\eta H^4$.
This proves (18).

On an unsafe step we instead have
\[
                     \eta w(w+w')\ge c_9>0 .                  \tag{19}
\]
In fact each term of
$\sum_i(\beta_i-\beta_i')(m_i'-m_i)$ is nonnegative
and at least one is bounded below by a fixed positive
constant by (3) and the opposite margins of absolute
value greater than two. Expanding with activation
$z_i$ on the old term and $z_i'$ on the new term
bounds the sum above by
$\eta g\cdot(g-g')+C\eta H^2$. The error uses the
readout bound at both ends and
$\|z_i'-z_i\|\le C\eta H$. This proves (19).

The exact identity for $I$ gives at every step
\[
 \Delta I + S_k/4
     =\tfrac54\sum_j\|\Delta u_j\|^2-\tfrac34\eta^2 q_k
     \le C_{10}\eta^2 H^2-\tfrac34\eta^2 q_k .                \tag{20}
\]
Fix a large data constant $C_0$ so on high pre-steps,
defined by $w>C_0 H$, the right side is at most
$-\eta^2 q_k/2$. Use this same $C_0$ in (5).
On every safe segment starting with $w\le C_0 H$
there is a fixed data constant $K_2$ such that
\[
                   \max w\le K_2 H^{3/2}
             \quad\text{including the last vertex}.
\]
Indeed suppose a first state exceeds $K_2 H^{3/2}$
for large $K_2>4C_0$. Start at the last state before
it at or below $K_2 H^{3/2}/2$. By (18) the increase
per step of the square until the crossing, including
its entering step, is at most $C K_2\eta H^4$.
Thus there are at least $c K_2/(\eta H)$ steps,
all but the first with pre-step square at least
$K_2^2 H^3/4$. At small $\eta H$ this costs at least
$c' K_2^3 H^2/\eta$ in $Q$, contradicting (5) for
$K_2$ large enough after its constants. No gradient
beyond the segment enters this argument.

On a safe segment starting at $w\le C_0 H$, summing
the equality in (20) and using (5) gives
\[
          I_{\rm end}-I_{\rm start}+\tfrac14\sum S_k
                                     \le C_{11}\eta H^6 .     \tag{21}
\]

Consider the maximal consecutive runs $[p,q)$ of high
pre-steps on the given horizon, using $q$ here as a
time index. Remove the initial high run if present.
Remove also every high run containing an unsafe update
or immediately preceded by one. For each removed run
with $p>0$ remove its one preceding low step $p-1$ as
well. These enlarged runs are disjoint. Remove the last
pre-step separately if it is low and unsafe. It may
have a high **terminal state** but no following high
pre-step on the horizon. Every remaining segment starts
at a low state and consists entirely of safe updates.
Indeed two consecutive low states cannot straddle
an unsafe update by (19) and small $\eta H^2$.

For any prescribed fixed $C_{12}$ we claim that after
decreasing the bound on $\eta H^9$, every removed
run with $p>0$ and $q<n$ satisfies
\[
                       \sum_{p\le k<q}q_k
                                   \ge C_{12} H^6/\eta .      \tag{22}
\]
Let $k$ be the first unsafe update in $[p-1,q)$.
The safe prefix from the low state $p-1$ up to
state $k$ gives $w_k\le K_2 H^{3/2}$, also true
when $k=p-1$. By (19) and small $\eta K_2^2 H^3$,
\[
                 w_{k+1}\ge c_9/(2\eta K_2 H^{3/2}).
\]
This is high
and therefore its pre-step belongs to the run since
$q<n$. Its square alone gives (22) by taking
$\eta H^9$ sufficiently small after $K_2,C_{12}$.

Take $C_{12}$ sufficiently large relative to $C_{11}$
and $C_{10}$. Each run in (22) pays by (20) for its
preceding low step and at least one allowance (21).
There are at most two other removed high runs, one
initial and one terminal, and at most one separate
last step. The number of remaining segments is bounded
by the number of removed runs plus two. Thus (20)–(22)
telescope to (2). The initial and terminal exceptions
contribute only a fixed number of $O(\eta H^6)$
allowances. This is where the weaker step restriction
on safe stretches is supplemented by the ninth power
for actual Hessian control across jumps.

## 7. Convergence and scope

On a tail satisfying (2), $I\ge-H^2$ gives
$\sum S_k<\infty$. Also $I$ is bounded above, so
all hidden vectors are bounded on that trajectory.
At fixed step the surviving rows therefore have
$R_j$ bounded below by a positive trajectory constant.
By $\|\Delta u_j\|\ge\eta |a_j|R_j/\sqrt2$ their
readouts are square summable. Under (1) the same
conclusion follows directly from the bound on $D$,
since the positive part of the change of $I$ is at
most $B^2\eta^2 d$. Apply the
[finite-endpoint argument](AVERAGED-LOSS-WITHOUT-A-CAP.md#5-from-square-sums-to-actual-convergence)
after the last death. This proves the stated convergence
in both cases.

Consequently if $A\le H$ eventually and $\eta H^9\le c$,
nonconvergence requires actual readout Hessian norm
exceeding $H^2$ at arbitrarily late times.
The statement allows $H$ to be prescribed
as a function of the step within that test. There is
no claim of convergence for trajectories with unbounded
readouts or without the curvature restriction. These
bounds alone do not establish the unrestricted ordinary
probe probability limit.

## 8. Finite checks

Run `python -B verify_o8_weighted_height.py`.
The replay tested 5,040 simultaneous logistic updates
with 233 changed gates, including 840 checks of the
safe growth bound. It checked the active-time averaging
and summation identities on 712 intervals, 108 of them
with mask changes. There are also 27 examples each of
a giant activation with an unsafe crossing and with a
positive saturated margin. On these extreme examples
some exponentially small logistic factors round to zero.
The integer and rational checks cover 19,909 possible
run and crossing patterns, 16 power comparisons and
216 upward-displacement cases. These finite checks
do not establish the arc limit or quantify the theorem's
uniform constants.
