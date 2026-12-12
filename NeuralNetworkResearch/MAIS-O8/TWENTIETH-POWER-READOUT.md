# O8 — sharpening the readout-only step to the twentieth power

Use exactly the hypotheses of the
[polynomial readout theorem](POLYNOMIAL-READOUT.md), including
the fixed step, nonzero readouts on the finite segment,
$L\ge4$, $0<\varepsilon\le1$, width two and $\|a\|\le H$,
$H\ge1$. Retain its notation $\mathcal D,\mathcal E,\mathcal Q,
\mathcal G,\mathcal W$ for the time-scaled residual, squared
residual, readout gradient, squared deep residual and actual
hidden work sums.

**Theorem.** For data constants $c,C>0$,
\[
 0<\eta H^{20}\le c
 \quad\Longrightarrow\quad
 I_n+\frac14\sum_{k<n}\Big(\|\Delta a_k\|^2+
                 \sum_j\|\Delta u_{j,k}\|^2\Big)
                         \le I_0+C\eta H^8 ,                  \tag{1}
\]
where $I=\sum_j\|u_j\|^2-\|a\|^2$. Thus on an infinite
tail where just the readout norm is at most a small multiple
of $\eta^{-1/20}$ the surviving rows converge to a finite
balanced endpoint with zero readouts. There is still no
restriction on positive or negative gate heights, number
of changes of sign, or number of mask changes.

Three modifications enter the proof. We use the
[cubic lag condition](CUBIC-LAG.md), pay with a smaller weight
on the gradient when both hidden norms are large, and
count excursions on the other stretches by a cutoff supported
away from zero.

## 1. Both hidden norms large

Use [the large-pair notation and proof](LARGE-PAIR-BUDGET.md)
on a stretch where both hidden norms are at least $D H$,
with $D$ a sufficiently large data constant. Write
$\gamma_0=\delta H^{-2}$, $\xi=\xi_0 H^{-2}$ with
$0<\xi_0\le\delta$ and
$\mathcal B_\xi=\xi\mathcal Q+\mathcal G_0/\xi$, using the
deep sum at cutoff $\gamma_0$. Use $\eta\le c\xi\gamma_0$.
For a mixed switch at the starting amplitude $M=A_0$ we need
only the following variant:
\[
    \mathcal B_\xi\le\kappa M^2
       \quad\Longrightarrow\quad
    \mathcal D\le C H^2(A_n^2+\mathcal B_\xi),\qquad
                    A_n\ge M/2 .                             \tag{2}
\]
The constants here are uniform in $\xi_0$. For a pure start
the same unrestricted estimate (3) of the large-pair proof
continues to hold.

Here are the changes through that proof. First impose the
temporary conditions $A\ge M/3$ and $\mathcal D\le K H^4$.
In the choice of the final interval take the **first**
equal-sign pre-step $t$ at which every row of magnitude
at least $A/8$ is unmarked. If there is no such pre-step
use $t=n$. The locked rows at that time, when present,
account for at least $63A_t^2/64$. Thus on the suffix the
old estimates give
\[
 A_n^2\ge(63/64)(1-C\gamma_0^2)A_t^2,\qquad
 \mathcal D([t,n))\le C(A_n^2+\mathcal B_\xi).
\]
The constant loss in the first comparison is used just once.

On the prefix, the reset at comparable magnitudes with both
rows unmarked still has opposite signs. The ratio variation
argument uses only $C\mathcal B_\xi/M^2$ and the jump bound,
so it is unchanged. Now on every exceptional step
(equal signs or the selected row marked) $A^2\le C e_0$
where $e_0$ is the squared deep charge at that step. Thus
\[
 \sum_{\rm exc}\eta A^2\le C\xi\mathcal B_\xi,\qquad
 \sum_{\rm exc}\eta A\sqrt q\le C\mathcal B_\xi .
\]
The strip argument before (10) of the large-pair proof costs
$C\xi\mathcal B_\xi/M\le C\kappa/H$ in gate variation because
$M\le H$. Each retained run satisfies $v^2\le C e_0$
at all its pre-steps, using the exceptional bound if necessary.
Thus (10)–(11) there cost $C\mathcal B_\xi$ without the
$\gamma_0^{-2}$ factor. In the error-length estimate (12)
there, the exceptional steps together cost at most
$C\xi\mathcal B_\xi/M$ in length. The new bound is
\[
 \sum_I E_I^2\le C(\xi\mathcal B_\xi/M)^2+
      C\xi\mathcal B_\xi\mathcal D/M^2
           \le C(\mathcal B_\xi+\kappa\gamma_0\mathcal D).
\]
These bounds apply also with the prefix residual sum alone.

The retained-work proof at scale $\sqrt K H$ still applies:
the signed prefix work is at most
$H^2/2+C\mathcal B_\xi+\gamma_0\mathcal D$,
and the squared errors and squared hidden increments are
$O(K H^2)$ by the temporary conditions. Thus the large-pair
inequalities (13), (15) and (16) all hold with
$\mathcal B_\xi$ in place of $\gamma_0^{-2}\mathcal B_\xi$.
Indeed on exceptional steps the absolute work and squared
amplitudes have precisely this improved charge, and on
nonexceptional marked rows it already held. The squared jumps
cost $(\eta/\xi)\mathcal B_\xi$. The same absorption therefore
gives the prefix bounds
\[
 A_t^2\ge(1-C\gamma_0^2)M^2-C\mathcal B_\xi,\qquad
 \mathcal D([0,t))\le C H^2(A_t^2+\mathcal B_\xi).
\]
Together with the locked suffix, $A_n\ge3M/4$ for small
$\delta,\kappa$ and $\mathcal D\le C H^4$ independently of
$K$. Choose $K$ larger than twice this last coefficient,
then $D$ large enough for the collinearity and locking bounds.
The same first passage through $M/2$ or $K H^4/2$ removes
the two temporary restrictions. This proves (2).

Apply [the mark-chain cuts](POLYNOMIAL-READOUT.md#3-cutting-a-stretch-with-both-hidden-norms-large)
using the test $\mathcal B_\xi([s,t))\le\kappa A_s^2$
instead. The sum of starting squares costs at most
$C(H^2+\mathcal B_\xi)$ and the selected intervals together
cost $C(H^4+H^2\mathcal B_\xi)$ in $\mathcal D$. This last
price is
\[
             C H^4+C\xi_0\mathcal Q+C H^4\mathcal G_0/\xi_0.   \tag{3}
\]

## 2. One bounded hidden row

Use [the disparity proof](LABEL-DISPARITY.md) with the same
$D_0$ and $\|u_j\|\le D_0 H$, but increase the threshold
for the partner to $Z>D_1 H^2$ on pre-steps. Keep its
$\gamma=c_\gamma H^{-4}$, $r=1/(8C_jH)$, $C_j=B D_0$,
$x=|a_j|$, $v=|a_l|$ and
$\mathcal T=\eta\sum_{x>r}x R_j$. In this section
$\mathcal G$ uses this $\gamma$. For any prescribed
$\epsilon>0$ we shall have
\[
       \mathcal D\le C_\epsilon(H^2+H^6\mathcal G)
                                       +\epsilon\mathcal Q    \tag{4}
\]
at $\eta\le c_\epsilon H^{-4}$. No cutoff parameter in (3)
depends on $\epsilon$.

Use trial bounds
\[
 \mathcal D\le 2K H^2,\qquad\mathcal T\le 2K H,\qquad
 \mathcal G\le\kappa H^{-4},\qquad\mathcal Q\le\lambda H^2 ,   \tag{5}
\]
where $\lambda\ge1$ can be prescribed arbitrarily large
and $0<\kappa\le1/\lambda$. Here $D_1$ can be increased
depending on $\lambda$ after the other constants are chosen.
The desired conclusions are $\mathcal D\le C_* H^2$ and
$\mathcal T\le C_*H$ with $C_*$ independent of $\lambda$.
For the height-gap argument of §2 of that proof, take weight
one in the estimate of $v$ at a high input of margin at most
three. Instead of the old bound for high coefficient mass we get
\[
 \mathcal A/R\le C_\alpha\left(
     \mathcal G+
     \frac{\mathcal Q+\mathcal G+H^2+\gamma\mathcal D+H\mathcal T}
          {R^2}\right).
\]
Indeed the small or oppositely signed case uses
$v\le C_\alpha(q+e)/R$ or $v\le C_\alpha H x/R$ with $x>r$.
In the positive-work case the deep nonlight negative terms
cost $C R^2\mathcal G$, using only the marked price for
$v^2$. This bound still gives the needed smallness for
$R>D_1 H^2$ with $D_1$ large relative to $\sqrt\lambda$.
The displacement stop and choice of sign $s$
are unchanged.

For $|w|=|s a_j|\le2r$ write $g_*=s g_j$. We use two
prices for $x[-g_*]_+$. The original (5) there with weight
$1/\lambda$ still applies, including its deep-indicator inequality.
On $r/4\le x\le2r$ there is also the bound
\[
       x[-g_*]_+\le C(H^2 e+\lambda^{-1}H^{-4}q)+\gamma d_j .             \tag{6}
\]
To prove (6), use the same cases.
In the case with no adverse deep gate use $\gamma d_j$.
If all adverse margins are bounded above and such a deep
gate exists, $x^2\le C e$. Thus $x|g_j|\le C_j H x\le C H^2 e$
because $x\ge r/4$. In the remaining case of that proof,
$s a_l<0$ and $vZ>C_0$, we have $|g_l|\ge c\tau Z$
and hence $x|g_j|\le1/4\le C\lambda^{-1} H^{-4}q$. We need (6)
only on this annulus.

Use the primitive argument there first with a piecewise
linear cutoff equal to one on $[r/2,r]$ and zero outside
$[r/4,2r]$, interpolating across both gaps. Its product
with $|w|$ is still uniformly Lipschitz. By (6)
\[
 \eta\sum_{r/2\le x\le r}|a_j g_j|\le
 C(r^2+H^2\mathcal G+\lambda^{-1} H^{-4}\mathcal Q+
                             \gamma\mathcal D+\eta\mathcal Q)
                              \le C' r^2 .
\]
Choose $c_\gamma$ sufficiently small after $K$. Also
$\|\Delta a\|^2\le\eta\mathcal Q$ on each step, at most
$r^2/10^4$ after choosing the step constant. This is all
that is needed to count the excursions reaching $x>r$
in §4 of that proof. The fixed-sign separator bound on their
intervals therefore gives $\mathcal T\le C_* H$ and
$\mathcal D_j\le C_*H^2$ there. No power of $\lambda$
or $\kappa^{-1}$ enters these constants.

On the remaining intervals the original full cutoff near
zero, with weight $1/\lambda$, gives
$\eta\sum_{x\le r}|a_jg_j|\le C(r^2+\mathcal Q/\lambda+\lambda\mathcal G+
\gamma\mathcal D_j)=O(H^2)$. This time no $O(r^2)$ bound
is needed. The individual bands in the same proof charge
$\mathcal D_j$ there at most $C H^2$ by the full deep-indicator
inequality. The partner estimate likewise uses only
$\mathcal Q/\lambda+\lambda\mathcal G=O(H^2)$ and $H\mathcal T=O(H^2)$.
Thus $\mathcal D\le C_* H^2$.

Now remove both trial conditions involving $\mathcal D,\mathcal T$
by first passage as in that proof. End each piece by appending
the first step violating either remaining condition in (5),
if present. With $K$ fixed after $C_*$, each piece costs at
most $(K+1)H^2$ and their number is at most
$1+H^4\mathcal G/\kappa+\mathcal Q/(\lambda H^2)$.
Choose $\lambda>(K+1)/\epsilon$ to obtain (4). More explicitly,
the gap parameters and the orientation cutoff in (6) can be
chosen before $K,\lambda$. The constants in the two excursion
and band estimates use only $\lambda\mathcal G\le H^{-4}$,
$\mathcal Q/\lambda\le H^2$ and $\eta\lambda H^4$ small.
Thus choose $K$ first, then $\lambda$ large, $D_1$ large and
$\kappa,c_\gamma,c_\epsilon$ small as required. The use of
unit weight just in the high coefficient mass
estimate is harmless because of its divisor $R^2$.

## 3. Assembling the interval bounds

Use the partition from §§3–4 of
[the readout-only proof](POLYNOMIAL-READOUT.md#4-combining-stretches).
Stop this partition at the first vertex with both training
maxima at most $D_1 H^2$. Up to that stop every stretch
with a hidden norm at most $4DH$ on one row uses (4) on
the whole stretch. All other stretches have both norms at
least $DH$ and use (3) on the selected intervals with gaps
as before. The number of stretches is unchanged at
$O(1+\eta\mathcal E/H^2)$. Use $D_0=4D$ and take $D_1$
large enough also to dominate $4BD$.

Choose $\epsilon$ small, then $\xi_0$ sufficiently small
in (3), and the disparity constants of §2. Retain the
smaller deep cutoff $\gamma=c_\gamma H^{-4}$ globally,
so $\mathcal G_0\le\mathcal G$. Equations (3)–(4) and
the endpoint count from §1 give, on this entire prefix,
\[
 \begin{split}
 \mathcal D_{\rm sel}
   &\le C_\epsilon(H^4+H^6\mathcal G+\eta H^2\mathcal E)
                                    +2\epsilon\mathcal Q,\\
 \mathcal Z
   &\le C_\epsilon(H^2+H^2\mathcal G+\mathcal Q+\eta\mathcal E).
                                                                  \tag{7}
 \end{split}
\]
The term $\mathcal Z$ sums squared endpoint amplitudes as
before. The number-of-stretches term in the first line comes
from $H^4$ per stretch.

Set $N=\lceil K_0 H^6\rceil$, $\zeta=1/N$, and
$Y=\mathcal G+\mathcal E_{\rm gap}$. The step restriction in
(1) ensures $\eta H^2N^3\le c_1$, $\eta N\le c_1\gamma$,
$\eta N^2\le1$ and $\eta H^2\le c_1\zeta$ after the other
choices. Use the cubic lag estimates and the same no-switch
bound (5) in the readout-only proof. Starting with
$q_0\le C_1 H^2$, we again get
\[
 Y\le C\left[H^2+
  (\mathcal D_{\rm sel}+\mathcal Q+\mathcal E)/N+\eta N\mathcal Z\right].
\]
By $\mathcal E\le\mathcal D_{\rm sel}+\mathcal E_{\rm gap}$
and (7), absorbing $C_\epsilon\eta H^2\mathcal E$ gives
\[
 \mathcal E\le C_\epsilon (H^4+H^6Y)+4\epsilon\mathcal Q .
\]
Hence $Y\le C'_\epsilon H^2+(C'_\epsilon/N)(\mathcal Q+H^6Y)$.
Choose $K_0$ large depending on the preceding constants, absorb
the last term and substitute back to obtain
\[
                    \mathcal E\le C''_\epsilon H^8+
                                                5\epsilon\mathcal Q .
\]
An initial run with $q>C_1 H^2$ is removed before applying
the partition at cost $\mathcal Q/C_1$ on that run. Choose
$C_1>1/\epsilon$ first.

The remaining suffix has both starting heights at most
$D_1 H^2$. Use exactly the projection stop of §5 there at
scale $H^2$ instead of $H$. The quadratic cap estimate
applies through any proposed first exit at a sufficiently
large fixed multiple of $H^2$ since $\eta H^4$ is small.
The total $\mathcal D$ through that vertex is at most
$C H^8$, so the increases of hidden norm squared are at most
$H^2+C\eta H^8\le 2H^4$. The same choice of a sufficiently
large threshold multiple, followed by a sufficiently small
step constant, excludes the exit. Thus
$\mathcal E\le\mathcal D\le C H^8$ on this suffix.
Sum the disjoint estimates and apply the simultaneous imbalance
identity as in the earlier proof with $\epsilon$ sufficiently
small. This proves (1) and the convergence assertion there.

## 4. Scope and checks

Run `python -B verify_o8_twentieth_power.py` and the
linked lag, label and interval tests. The finite checks cover
the new cutoff, scale and error comparisons. They included
4,225 exact primitive comparisons, 4,914 two-time checks
(1,154 with differing masks), 702 fixed-lag sums and 48
power tests. Independent AI review checked both the cubic
estimate and the step and constant accounting. No end-to-end
formalization, numerical value of $c$, or ordinary probability
limit for unrestricted Gaussian initialization is claimed.
The remaining issues include trajectories exceeding all
these readout bounds at a fixed step and the verdict near
some zero-logit limits.
