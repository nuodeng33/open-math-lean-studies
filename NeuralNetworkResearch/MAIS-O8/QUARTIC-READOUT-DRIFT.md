# O8 — a quartic readout potential at width two

Use [the residual-scale drift estimate](RESIDUAL-SCALE-DRIFT.md)
at width two. No restriction on changes of activation,
deaths or negative depths is imposed. Keep the finite
cap $\|a\|\le H$, $z_{ji}=[u_j\cdot x_i]_+\le H$,
$H\ge1$, including the final state. Here $L\ge4$,
$0<\varepsilon\le1$ and $B=2L+1$. Write
\[
 m_i=y_i\sum_j a_j z_{ji},\quad
 \beta_i=\omega_i/(1+e^{m_i}),\quad
 g_j=\sum_i y_i\beta_i z_{ji},\quad
 R_j=\sum_{i:z_{ji}>0}\beta_i .
\]
Use $Q=\sum_k\|g_k\|^2$, $D=\sum_{k,j}a_{j,k}^2R_{j,k}$
and the deep residual $r_j=\sum_{i:z_{ji}>0,\ z_{ji}\ge\gamma |a_j|}\beta_i$.
Define $D_d=\sum_{k,j}a_{j,k}^2 r_{j,k}^2$.

**Theorem.** At width two there are data constants $c,C>0$
such that
\[
        \eta H^4\le c\quad\Longrightarrow\quad
            \eta Q\le C H^2,\qquad \eta D\le C H^4 .           \tag{1}
\]
The full two-row norm of the readout is used even when
one row has arbitrarily small magnitude. On the three
selection ranges the Gaussian error exponent becomes
$\eta^{-1/2}$. This estimate still leaves Gaussian mass
outside the growing initial cap at each fixed step.

## 1. Paying the deep residual by a quartic potential

Take $\gamma=\gamma_0 H^{-2}$, $0<\gamma_0\le1$.
In this section work at one pre-step and put
\[
   A=\|a\|,\quad d=\sum_j a_j^2 R_j,\quad
   e_d=\sum_j a_j^2 r_j^2,\quad
   P=\sum_j a_j^2 r_j,\quad W=a\cdot g .
\]
We claim with constants independent of $\gamma_0$
\[
 P+\gamma\sum_j |a_j g_j|
      \le C_1 A^2 W+C_2 H^2(\|g\|^2+e_d)+C_2\gamma H^2 d .   \tag{2}
\]
An input is called light if $m_i>1$. Each other input
has $\beta_i\ge\ell:=\min_i\omega_i/(1+e)$. Call a row
marked if it has a deep input which is not light.
On a marked row $a_j^2\le e_d/\ell^2$, so
$a_j^2 r_j$ and $|a_j g_j|$ are $O(e_d+\|g\|^2)$.
In particular its contribution to $A^2 W$ is bounded
in absolute value by $C H^2(e_d+\|g\|^2)$.

On an unmarked row $j$, all deep inputs are light.
If $r_j>0$, a light input implies $1<\sqrt2 H A$.
On every such row
\[
 \gamma |a_j g_j|
       \le\gamma H |a_j|r_j+\gamma^2 a_j^2 R_j
       \le\sqrt2 A^2 r_j+\gamma^2 a_j^2 R_j.                  \tag{3}
\]
The first term is absent when $r_j=0$.
It remains to control $A^2\sum_{\rm unmarked} r_j$.

If no row is marked, $W=\sum_i\beta_i m_i$ is at least
the total light mass minus $\gamma d$, since on nonlight
inputs every active contribution has absolute magnitude
below $\gamma a_j^2$ or is zero. The light mass is at
least $(r_1+r_2)/2$. If both rows are marked, the bounds
above already suffice.

Suppose just $l$ is marked, and $j$ is the other row.
At every deep input of $j$,
$y_i a_j z_{ji}=m_i-y_i a_l z_{li}>1-H|a_l|$.
On shallow gates bound negative contributions directly.
Consequently
\[
 \begin{split}
       A^2 W&\ge A^2 r_j - A^2 H |a_l|r_j
                    -\gamma A^2 d - C H^2(e_d+\|g\|^2),\\
       A^2 H |a_l|r_j
           &\le \tfrac12 H^2 a_l^2+\tfrac12 A^4 r_j^2
             \le C H^2 e_d .
 \end{split}
\]
For the last step use $A^4\le H^2(a_l^2+a_j^2)$,
$r_j\le1$ and the marked-row bound. The two-row
assumption is used exactly here. Together the cases give
$A^2 W\ge \tfrac12 A^2\sum_{\rm unmarked}r_j
-C H^2(e_d+\|g\|^2)-\gamma H^2 d$.
With (3) this proves (2), also when $W$ is negative.

Convexity of the fourth power of the norm yields
\[
              \|a+\eta g\|^4-\|a\|^4\ge4\eta A^2 W .
\]
Summing (2) on the capped segment proves
\[
 \sum_k P_k+\gamma\sum_{k,j}|a_{j,k}g_{j,k}|
        \le C(H^4/\eta+H^2(Q+D_d)+\gamma_0 D).               \tag{4}
\]

## 2. Using all deep gates

For $\eta\le\gamma$ use the
[small-height displacement estimate](POLYNOMIAL-CAP-DRIFT.md#1-displacement-from-small-active-heights)
with **all** active shallow gates as the designated
subset at each step. It gives
\[
 D\le C\left(\sum_k P_k+\gamma\left(
                       H^2/\eta+\sum_{k,j}|a_{j,k}g_{j,k}|\right)\right).
\]
Indeed on each same-sign row band with starting magnitude
$M$ and pre-step magnitudes in $[M/2,2M]$, each designated
gate has both signed endpoint distances at most
$2(\gamma+B^2\eta)M$ by the step bound. The remaining
hidden increment has norm at most $B\eta|a_j|r_j$.
Use the separator to bound $\eta\sum |a_j|R_j$ by a
constant times the displacement, then multiply by
$2M/\eta$. A completed band exit costs
$M^2\le4\eta\sum_{\rm band}|a_j g_j|$, with one last
incomplete band per row. Zero pre-steps need no band.

Fix $\gamma_0$ sufficiently small after the constants
in this inequality and (4). Absorb the term in $\gamma_0 D$.
We have proved the improved relation
\[
                  D\le C_3(H^4/\eta+H^2(Q+D_d)).              \tag{5}
\]

## 3. Closing the drift and applying it

Take $N=\lceil C_4 H^2\rceil$ in
[the gain inequality (5)](RESIDUAL-SCALE-DRIFT.md#2-choosing-the-endpoints-by-a-repeated-mask).
Choose $C_4$ large enough to absorb the coefficient
of $Q+D_d$ from $C_2 D/N$ using (5). Its remaining
term is $O(H^2/\eta)$. Taking $\eta H^4$ sufficiently
small after this choice gives $\eta H^2 N\le c_1$,
$\eta N\le c_1\gamma$ and $\eta\le\gamma$.
Since the total gain is at most $C H^2$ and
$NH^2\le C H^2/\eta$, it follows that
$Q+D_d\le C H^2/\eta$. Now (5) proves (1). Capped
surviving rows on an infinite tail converge to finite
balanced zero-readout endpoints by the same
[finite-energy argument](AVERAGED-LOSS-WITHOUT-A-CAP.md#5-from-square-sums-to-actual-convergence).

For the [width-two initial-cap proof](POLYNOMIAL-CAP-DRIFT.md#5-width-two-and-growing-initial-caps)
take $D_0=d_0\eta^{-1/4}$ with $d_0>0$ sufficiently
small, and $H=6K_0(D_0+1)$. On every stopped prefix
each imbalance increases by at most $B^2\eta^2D
\le C\eta H^4\le1$ by (1), shrinking $d_0$ then the
step bound. The limiting Gram norm after step scaling
on the convergent alternative is at most $\eta H^2/2
=O(\eta^{1/2})$. Thus the projection, escape and
selection conclusions there apply unchanged.

In particular at width two, fixed positive Gaussian scale
$\sigma$ and sufficiently small fixed step in the ranges
\[
 \{4\}\times(0,28/55)\ \cup\
 \{5\}\times(0,110/239)\ \cup\
 \{6\}\times(0,16/37)
\]
for $(L,\varepsilon)$, let $P_S$ denote the
[positive stopping sum](INITIAL-CAP-WIDTH-TWO.md#3-probability-by-finite-stopping-events)
at that step. Then
\[
 P_S\le\liminf_k q_\eta(k)\le\limsup_k q_\eta(k)
 \le P_S+(1+2L^2)\exp\left(-\frac{d_0^2}{2 B^2\sigma^2}
                                              \eta^{-1/2}\right).
\]
This uses the original independent Gaussian tail union
bound on the readout norm and the rectified gates.
It does not require that every activation mask stabilize.
Neither $d_0$ nor a numerical threshold for the step
is computed here.

## 4. Checks

Run `python -B verify_o8_quartic_readout.py` for 4,000
rational evaluations of the pointwise inequalities.
The tests include 54 cases with a single marked row,
a deep light input on its partner and negative total
work. The heights and positive masses are prescribed,
as allowed by the local algebra. These checks do not
simulate a limiting probability. The quartic potential
was suggested in an independent AI analysis. The proof
uses the full readout norm and needs no truncation.
