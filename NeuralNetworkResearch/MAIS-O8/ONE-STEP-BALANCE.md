# O8 — exact readout balance and its loss after one step

This example tests the [exclusive-height and gradient conditions](EXCLUSIVE-HEIGHT-TEST.md).
For every fixed $L\ge4$ and $0<\varepsilon\le1$, the
instantaneous conditions there, even $g_1=g_2=0$,
are compatible at unbounded parameter and readout
scales. For the states constructed below the **next**
readout gradient has a diverging component at any
fixed step $\eta>0$. In particular the two-step test
removes this family at large scales.

The construction extends the [bounded-readout example](CANCELED-WRONG-GATES.md#5-static-obstruction-to-a-pointwise-replacement).
The limits below are along a family of initial states,
not time limits of a single orbit. We use the exact
coin-line inputs $x=(1,p,c)$ and labels $y=\operatorname{sgn}(c-p)$.
Write $w=\varepsilon/L^2$ for an off-top weight and
$w_+=w+(1-\varepsilon)/L$ for each top weight.

## 1. The static equations

Take $r\to\infty$, $C=10L$, $M=r^{1/3}$ and
$\nu=\exp(-2r)$. Use $a=(M,-M\nu)$ and the affine
preactivations
\[
  U_1=(Cr(c-L+2)-s/2)/M,\qquad
  U_2=(M U_1-\phi)/(M\nu),\qquad
  \phi=r(L-1-p)+b+(2r+b+s)(c-L+1).
\]
We will take $0<b,s<1$. Below $c=L-2$ both rows
are off for large $r$. At $c=L-2$ the first is off,
$\phi=r(L-3-p)-s$ and the second is on at just
$p=L-3,L-1,L$. The corresponding margins are
$-s/2,2r+s/2,3r+s/2$. At $c=L-1,L$ both rows are on
and the logit is $\phi$. In particular at $c=L-1$
the two closest inputs, with $p=L-2,L$, have margins
$r+b,r-b$. All other positive margins are at least
$2r$. Here $g_j=\sum_i y_i\beta_i z_{ji}$.

Write $f(x)=1/(1+\exp x)$. For each $s\in[0,1]$
solve $g_1=0$ for $b$ using
\[
 \frac{M g_1}{w(Cr-s/2)}
  =\sum_{h=1}^{L-1} f(hr+b)-f(r-b)
     +\frac{w_+}{w}\frac{2Cr-s/2}{Cr-s/2}
                     \sum_{h=2}^{L+1}f(hr+2b+s).
\]
This expression decreases strictly, is positive at zero
and negative at one for all sufficiently large $r$.
In fact its value at zero is $O(e^{-2r})$ and the
absolute derivative on $[0,1]$ is at least a fixed
multiple of $e^{-r}$ by the two leading terms. Hence
$b=b(s)=O(e^{-r})$ uniformly and is continuous by
uniqueness and compactness.

With this choice the exact radial expression is
\[
     a\cdot g=\sum_i\omega_i m_i f(m_i)
        =2wr e^{-r}(1+o(1))-w(s/2) f(-s/2).
\]
The expansion is uniform on $[0,1]$. At zero interpret
the last term by continuity. The expression has opposite
signs at zero and one. Any interior root gives $g_2=0$
as well, and satisfies
\[
                         s\sim8r e^{-r}.                       \tag{1}
\]
Indeed the equality first forces $s\to0$, then
$f(-s/2)\to1/2$. The chosen states have no gate ties.

## 2. The height and coverage tests

The weak readout has magnitude $M\nu$. At $(L-3,L-2)$
its exclusive wrong activation satisfies
\[
    z^-=\frac{s}{2M\nu}\sim \frac{4r e^r}{M},\qquad
    \mathcal E=w s/2\sim4wr e^{-r}.
\]
Both activation maxima divided by $A$ tend to infinity,
as does the first row's wrong maximum divided by $A$,
using $(L,L-1)$. Also $R\ge w/2$ and $R_1=O(e^{-r})$,
so $V=O(e^{-r})$. Consequently every static condition
of [the gradient test (1)](EXCLUSIVE-HEIGHT-TEST.md)
holds for all large $r$, for any of the fixed cutoffs
there. This is a test of its pointwise inequalities.
Membership in the event of infinite future reversals
is not asserted.

## 3. Exact simultaneous step

Write $h_j=\sum_{U_{ji}>0} y_i\beta_i x_i$ at the
constructed state. The readouts remain exactly fixed
through this first step. For the hidden updates use
\[
 \begin{split}
 h_1&=w e^{-r}(0,-2,0)+O(e^{-2r}),\\
 h_2&=\tfrac w2 x_{L-3,L-2}+O(r e^{-r}),\\
 \Delta U_{1i}&=\eta M h_1\cdot x_i,\qquad
 \Delta U_{2i}=-\eta M\nu h_2\cdot x_i .
 \end{split}
\]
Indeed the nearest two shared inputs give the displayed
difference in $h_1$ and the unique negative margin gives
the leading term of $h_2$. No signed height changes sign
at fixed $\eta$ and sufficiently large $r$. In particular
at $c=L-2$ the distance of the first gate from zero
is $s/(2M)$, and its relative change is
$O(\eta M^2/r)=o(1)$ by (1). Even the smallest absolute
second-row gate at that level diverges.

At a shared input the margin changes by
\[
   \Delta m_i=\eta M^2 y_i (h_1+\nu^2 h_2)\cdot x_i .
\]
For each of the nearest two, $p_i=L-2,L$, this yields
\[
  \Delta\beta_i=
     2\eta M^2 w^2 e^{-2r}y_i p_i(1+o(1)),\qquad
  z_{2i}=\frac{r}{M\nu}(C-y_i+o(1)).
\]
Indeed $\Delta m_i=o(1)$ and $f'(m_i)=-e^{-r}(1+o(1))$
also at intermediate arguments. At every other shared
input the change in residual is $O(\eta M^2 e^{-3r})$.
For the exclusive active inputs it is $O(\eta M^2\nu^2)$
by the second-row motion and bounded derivative.

Subtract the initial $g_2=0$. The term containing the
change of heights times the new residuals is
$O(\eta M\nu)$, and all the old heights are
$O(r/(M\nu))$. Thus the two leading terms alone give
\[
       g'_2\sim 2\eta M r w^2
                     \big[(C-1)(L-2)+(C+1)L\big] .            \tag{2}
\]
In particular $|g'_2|^2/\mathcal E\to\infty$ at every
fixed positive step. This excludes all sufficiently
large members from [the two-step condition](EXCLUSIVE-HEIGHT-TEST.md#4-checking-one-step-ahead).
It does not give a uniform exclusion as $\eta$ tends
to zero independently of $r$, nor does it exclude a
different configuration remaining near balance.

## 4. Checks

Independent AI review checked the two balances,
the mask stability and the leading coefficient in (2).
The [high-precision replay](verify_o8_one_step_balance.py)
uses `mpmath`. Run `python -B verify_o8_one_step_balance.py`.
It solves the two scalar equations numerically, constructs
the original two affine rows, evaluates all grid margins,
applies the simultaneous step and recomputes the gradients.
It checked 72 cases at lengths 4, 5, 6 and 9, diversities
$1,1/5,1/50$, steps $10^{-4},0.03$ and $r=28,55,96$.
The largest relative errors for (1), (2) and the
exclusive-height equivalent together were below
$2.7\cdot10^{-9},5.0\cdot10^{-21},7.8\cdot10^{-39}$,
respectively by increasing $r$. These are finite checks
of a one-step calculation, without a claim that either
tested step satisfies any separate convergence threshold.
