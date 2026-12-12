# O8 — long intervals of cancellation with arbitrarily small readout gradients

Use the original coin-line data, $L\ge4$, $0<\varepsilon\le1$,
two rows and any fixed $\eta>0$. Take $x=(1,p,c)$ with
$0\le p\le L$, $1\le c\le L$, $p\ne c$ and
$y=\operatorname{sgn}(c-p)$. The per-input weight is
$w=\varepsilon/L^2$ off the top line and
$w+(1-\varepsilon)/L$ at $c=L$. At step $k$ use
\[
 \begin{gathered}
  U_{ji}=u_j\cdot x_i,\quad z_{ji}=[U_{ji}]_+,\quad
  m_i=y_i\sum_j a_j z_{ji},\qquad
  \beta_i=\omega_i/(1+\exp m_i),\\
  g_j=\sum_i y_i\beta_i z_{ji},\qquad
  h_j=\sum_{U_{ji}>0}y_i\beta_i x_i,\qquad
  a'_j=a_j+\eta g_j,\quad u'_j=u_j+\eta a_j h_j .
 \end{gathered}
\]
In particular we do not tune the step over time, or
change the data to produce a small residual.

**Theorem.** Let $r\to\infty$, $M=r^{1/5}$, $h=e^{-r}$,
$\nu=h^2$ and
\[
                 n_r=\left\lfloor
                    \frac{r^{-1/10}}{\eta M^2 h}\right\rfloor .
\]
There are initial states whose actual simultaneous
trajectories have, uniformly over $0\le k\le n_r$,
\[
 \begin{split}
 &a_1/M\to1,\qquad a_2/(-M\nu)\to1,\qquad
       \mathcal E_k=\sum_i\omega_i[-m_{i,k}]_+
                                     \sim4wrh,\\
 &\text{a unique negative margin at }(p,c)=(L-3,L-2),
     \qquad z^-_k\sim 4rh/(M\nu),\\
 &\frac{\|g_k\|^2+\|g_{k+1}\|^2}{\mathcal E_k}\longrightarrow0 .
 \end{split}                                                   \tag{1}
\]
Here $z^-$ is the height on row two at the exclusive
negative margin. All gate signs are strict and constant.
Both wrong maxima divided by $A=\|a\|$ tend to infinity.
All the pointwise tests of [the exclusive-height bound](EXCLUSIVE-HEIGHT-TEST.md),
including its two-step refinement, hold for any fixed
positive choices of their cutoffs at sufficiently large $r$.
Moreover
\[
 \frac{\eta}{M^2}\sum_{k<n_r}\mathcal E_k
       \sim 4w r^{1/10}\ \longrightarrow\infty,\qquad
 \frac1{M^2}\sum_{k<n_r}
             \left(\|\Delta a_k\|^2+\sum_j\|\Delta u_{j,k}\|^2\right)
                                      \longrightarrow0 .       \tag{2}
\]
For any one sufficiently large finite $r$, the strict
tests and finite inequalities with slack continue to
hold on an open set of positive probability at every
positive Gaussian scale. There is no uniform lower bound
on this probability.

This is an obstruction to bounding the accumulated
hinge on arbitrary high intervals by a fixed multiple
of the band scale squared plus squared increments.
It does **not** establish infinite reversals, unbounded
growth along a single trajectory, nonconvergence of
the probe probability or failure of any estimate
requiring a subsequent reversal. Long persistence
itself need not cause a substantial change in radius.

## 1. A tilted pair of gates

The [exact instantaneous balance example](ONE-STEP-BALANCE.md)
loses that balance in a single step. Here tilt the
initial first affine gate so that its only delicate
off input at the next-to-last lower line has $p>0$.
Set $C=10L$, $s=8rh$ and initially
\[
 \begin{split}
 M U_1&=Cr(c-L+2)+(p-(L-3))-s/2,\\
 \phi&=r(L-1-p)+(2r+s)(c-L+1),\qquad
 M\nu U_2=M U_1-\phi .
 \end{split}                                                   \tag{3}
\]
These are affine functions as required. Both gates are
off at $c<L-2$. At $c=L-2$, both are off for $p<L-3$,
only the second is on at $p=L-3$, and both are on
at $p=L-1,L$. The point $p=L-2$ is absent. At the
top two levels both are on. Use the notation
\[
 x_0=x_{L-3,L-2},\qquad x_+=x_{L-2,L-1},\qquad
 x_-=x_{L,L-1}.
\]
At $x_0$ the signed heights are $-4rh/M$ and
$4rh/(M\nu)$, respectively. At $x_+,x_-$ the
initial logits with readouts $(M,-M\nu)$ are
$r,-r$. Every other shared margin is at least $2r$
for these reference readouts.

## 2. Estimates through a finite choice of weak readouts

Use normalized readout coordinates $d,v$ given by
\[
       a_1=M(1+d/r),\qquad
       a_2=-\nu a_1+\nu M v/r .
\]
Keep $|d|\le1$, $|Cv|\le1/4$ as the desired range.
Set $d_0=0$. We prove that along a segment through
$k\le n_r+2$, as long as the $v$ coordinates stay in
their range, the $d$ coordinates also stay in range,
and the masks at all states are the initial ones.

For the induction also impose, through the current
state, the bounds
\[
    \|u_{1,k}-u_{1,0}\|\le D\eta M h k,\qquad
    \|u_{2,k}-u_{2,0}\|\le D\eta M\nu k .                      \tag{4}
\]
Here $D$ is a sufficiently large fixed data constant.
Under these bounds, shared margins differ from their
values at the current readouts and initial gates by
$O(\eta M^2(h+\nu^2)k)=O(r^{-1/10})$.
At $x_0$ only the second term occurs and this error is
$O(r^{-1/10}\nu^2/h)=o(rh)$. Uniformly at such states
the margins at $x_+,x_-$ are
\[
                       r+d-v\ \pm\ Cv+o(1),
\]
since the logit before taking the label sign is
$(1+d/r)\phi+(v/r)(M U_{1,0}-\phi)$ on shared inputs.
Other shared margins are at least $2r-O(1)$, and
$m_0=-4rh(1+o(1))$. Let
\[
            P=e^{-d+v-Cv},\qquad Q=e^{-d+v+Cv}.
\]
Then $\beta_+=wh(P+o(1))$, $\beta_-=wh(Q+o(1))$,
other shared residuals are $O(h^2)$ and
$\beta_0=w(1/2+o(1))$. Inactive inputs do not contribute
to the updates. In particular
\[
 \begin{split}
 h_1&=wh(Px_+-Qx_-+o(1)),\qquad \|h_2\|=O(1),\\
 |g_1|&=O(rh/M),\\
 \frac{g_2}{w r h/(M\nu)}
       &=(C-1)P-(C+1)Q+2+o(1),\\
 \frac{a\cdot g}{wrh}&=P+Q-2+o(1).                             \tag{5}
 \end{split}
\]
The $+2$ in the third line uses $x_0$ and its positive
label. In the fourth line its negative margin gives
$-2$. The other shared inputs at margins at least
$2r-O(1)$ are harmless even after multiplying by
their large second-row heights because those heights
are $O(r/(M\nu))$. The hidden bounds in the first
line allow (4) at the next step by choosing $D$ larger
than the leading bounds. Choose $D$ first from the
limiting bounds on the fixed rectangle, then $r$ large
enough for the errors with that fixed $D$.

Suppose the next $v'$ is in range as well. Independently
of this extra condition
$|d'-d|=O(\eta r^2 h/M^2)=o(1)$. Thus
$a'_1=O(M)$ and $a'_2=O(M\nu)$ if $v'$ is in range.
In particular $g_2=O(M\nu/\eta)$ on this step.
This is $o(rh/(M\nu))$ and $a_2g_2=o(rh)$ at fixed
step. Two consequences follow.

1. If $d\ge1/2$ then $P+Q\le
   2e^{-1/2+1/(4C)}\cosh(1/4)<2$. If $d\le-1/2$
   then $P+Q\ge 2e^{1/2-1/(4C)}>2$. The radial identity
   in (5) forces $g_1$ to point inward at both ends.
   Together with the small increment this gives
   $|d'|\le1$.
2. The third line of (5) gives
   $P/Q\le(C+1)/(C-1)+o(1)$ since $Q$ is bounded
   below. But
   \[
        \frac{x_-\cdot x_0}{x_+\cdot x_0}
           =1+\frac{2(L-3)}
            {1+(L-2)(L-3)+(L-1)(L-2)}
                         >1+\frac{2}{C-1}.
   \]
   Hence $h_1\cdot x_0<0$ for all large $r$. The first
   gate at $x_0$ moves further down on this step,
   since $a_1>0$. At every other input its initial
   absolute signed height is at least $1/(2M)$ and
   (4) gives total change $O(r^{-1/10}/M)$.
   All second-row signs persist by (4) since their
   least initial absolute height is at least
   $4rh/(M\nu)$ for large $r$.

This proves the induction under the condition on $v$.
It does not assume that the actual gradients vanish.

## 3. Choosing just the initial value

The exact equation for the other coordinate is
\[
                 v'=v+\frac{\eta r}{M\nu}(g_2+\nu g_1).
\]
At $Cv=1/4$ the leading normalized expression for $g_2$
in (5) is
\[
          2-2e^{-d+v}\big(C\sinh(1/4)+\cosh(1/4)\big)<0
\]
uniformly for $|d|\le1$ since $C\ge40$. At $Cv=-1/4$
it is strictly positive with the same uniformity by
changing the sign of the hyperbolic sine. The increment
scale $\eta w r^2 h/(M^2\nu^2)$ tends to infinity.
Consequently the next value exceeds the opposite
boundary strictly in either case. Only estimates at
the current state are needed for this exit statement.

Start with the whole closed interval for $v_0$.
At the induction stage there is a closed subinterval
of initial values on which all $v_0,\ldots,v_k$ stay
in range, and $v_k$ takes the two boundary values at
the two endpoints, in some order. The previously
proved bounds imply strict masks through $k$.
The next value is a continuous function on this
subinterval since all pre-step masks are fixed.
At its endpoints it crosses the opposite boundaries.
There is a smaller closed interval where the next
value stays in range and takes the boundary values
at its endpoints. For example take the first crossing
of the farther boundary and the last crossing of the
nearer one before it, reversing orientation as needed.
This proves the induction without a monotonicity
assumption on the iterated map.

Continue through $n_r+2$ and choose an initial value
with $v_{n_r+2}=0$ by continuity. No earlier $v$ can
be on the boundary by the strict exit statement.
This chooses one initial point for the entire segment,
without imposing any new control during training.

## 4. Size of the accumulated terms

The weak-exclusive margin and gate and both readouts
have the asymptotics (1) by (3)–(5). Since $R_1=O(h)$,
$R_2\ge w/3$ and $a_2/a_1\sim-\nu$, coverage tends to
zero. At $x_-$ the first wrong height is of order
$r/M$, and at $x_+$ the second wrong height is of
order $r/(M\nu)$. The smaller of these divided by
$A$ tends to infinity. The exclusive wrong height
divided by $A$ does too. Through index $n_r+1$,
\[
            |g_1|=O(rh/M),\qquad |g_2|=O(M\nu/\eta).
\]
Their squared sum is $o(rh)$, proving the two-gradient
assertion. Hidden step sizes are $O(\eta M h)$ and
$O(\eta M\nu)$, respectively. In particular
\[
 \frac1{M^2}\sum_{k<n_r} S_k
 \ \le\ O\left(n_r\left(\frac{\eta^2 r^2 h^2}{M^4}
                           +\nu^2+\eta^2 h^2\right)\right)=o(1).
\]
Summing the negative work gives (2) by $M^4=r^{4/5}$.
All estimates are uniform through the indicated times.

More generally $M=r^\alpha$ and
$n_r=\lfloor r^{-\beta}/(\eta M^2 h)\rfloor$ work for
fixed $\alpha,\beta>0$ with $4\alpha+\beta<1$.
The errors from (4) in shared logits are $O(r^{-\beta})$,
the single-step changes of $d$ are still exponentially
small, and the normalized hinge sum is asymptotic to
$4w r^{1-4\alpha-\beta}$.

Every state under consideration stays away from the
activation boundaries on this finite segment. Thus the
steps and gradients are continuous in a neighborhood
of the selected initial condition. The strict gates,
orientations, tests with fixed cutoffs, and versions
of (1)–(2) with slack persist in a nonempty open set.
Independent nondegenerate Gaussians have positive density
there. The argument gives neither an infinite nested
selection at fixed $r$ nor control of the mass of these
sets as the length of the segment increases.

## 5. Independent checks

Independent AI review checked the tilted gate, the two
leading residuals, the inward and outward inequalities,
the induction and the normalized estimates. The
[finite replay](verify_o8_long_balance.py) requires
`mpmath`. Run `python -B verify_o8_long_balance.py`.
It uses Newton shooting with differentiated iterates
to find the initial weak readout for a short horizon.
It then repeats the trajectory from this one initial
value using only the original simultaneous update,
without any derivative arrays in the update.

At step $10^{-3}$ the lengths $4,5,6$ were tested
with diversities $1,1/5,1/50$, respectively, and
$r=20,23,26$ over six, five and five steps. The maxima
of $\|g_k\|^2/\mathcal E_k$ over these pre-steps were
below $8\cdot10^{-19},1.7\cdot10^{-21},2.4\cdot10^{-24}$
respectively. The calculation uses high precision, not
certified interval bounds. It does not numerically
iterate the exponentially long horizon of the theorem.
