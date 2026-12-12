# O8 — uniform excursions and logarithmic residual concentration

Use the [fixed-mask residual clock](FIXED-MASK-RESIDUAL-TIME.md)
at positive diversity, $L\ge4$, with two infinitely
reversing surviving rows and nonzero finite-time readouts.
Reset on the fixed-mask tail. With $z_{ji}=[u_j\cdot x_i]_+$,
$I_j$ the fixed active set, $I=I_1\cup I_2$ and
$\theta=(a,u)$, put
\[
 \begin{gathered}
 m_i=y_i\sum_h a_h z_{hi},\quad
 \beta_i=\omega_i/(1+e^{m_i}),\quad R_j=\sum_{i\in I_j}\beta_i,\quad
 R=\sum_{i\in I}\beta_i,\quad
 f_j=|a_j|R_j,\qquad D_2(T)=\sum_{k<T,j} f_{j,k}^2,\\
 g_j=\sum_i y_i\beta_i z_{ji},\qquad
 d_k=(\theta_{k+1}-\theta_k)/\eta.
 \end{gathered}
\]
The readout part of $d$ is $g$. Use the single fixed union
to define $\ell=\sum_{i\in I}\omega_i\log(1+e^{-m_i})$,
$K\ge 1/\min_i\omega_i$, $p=1-e^{-K\ell}$,
$\Psi=-K^{-1}\log(e^{K\ell}-1)$ and
$\tau_k=\sum_{n<k}p_n$. Thus $R\le p\le KR$, $0<p\le1$.

**Theorem.** For every $\epsilon>0$, constants $c,C>0$
and a positive upper step bound can be chosen from the
data and $\epsilon$ as follows. On each finite horizon
$[0,T)$ and at any such sufficiently small fixed step,
except for pairs $(j,k)$ of total $f_{j,k}^2$ weight
at most $C_{\rm init}+\epsilon D_2(T)$, the following hold.
Write $l=3-j$, $a=|a_{j,k}|$, $r=R_{j,k}$ and $f=ar$.
Then
\[
             \eta r a^2\ \ge\ c\log\frac1{\eta p_k}.            \tag{1}
\]
Moreover there is an interval of steps $[b,e)$ within the
horizon containing the entire clock neighborhood
$|\tau_m-\tau_k|\le c/\eta$, with $c/\eta$ time available
on both sides of $k$. On that interval, uniformly,
\[
 \begin{split}
       \sum_{m=b}^{e-1} R_{j,m}&\le Cr,\qquad
       \max_{b\le m\le e}\|\theta_m-\theta_k\|\le C\eta f,\\
       \max_{b\le m\le e}|a_{l,m}|&\le C\eta f,\qquad
       \max_{b\le m<e}|g_{j,m}|\le C\eta f .                    \tag{2}
 \end{split}
\]
Initial constants may depend on the trajectory and step
but not on the horizon. The index $m$ here is a time,
distinct from the margin $m_i$ of input $i$.

The earlier [contact estimate](FIXED-MASK-CONTACTS.md)
had an inverse square root of $\eta r$ in the squared
readout lower bound and the coefficient $\sqrt\eta$
in the derivative estimate at $k$. Here the derivative
bound on the whole interval uses the **single** scale
$f_{j,k}$, not the potentially much smaller current
$f_{j,m}$. No nested-mask or span restriction is used.

## 1. A segment on both sides of the tested state

For $N=c_0/\eta$ as in
[the time pair proof](FIXED-MASK-RESIDUAL-TIME.md#4-positive-row-sums-and-time-pairs),
partition $[0,\tau_T]$ into equal real intervals of lengths
between $N/16$ and $N/8$ if $\tau_T\ge N/16$.
Assign each step to the interval containing its right
endpoint $\tau_{k+1}$, using intervals open on the left.
Each bin has total $p$ mass equal to its length up to
one, hence comparable to $1/\eta$. Take $N$ sufficiently
large throughout. Discard the first and last bins.
Their total weight is at most
$C N\max_{k\le T}\|\theta_k\|^2
 \le C_{\rm init}+C\eta D_2(T)$
by the [historical bound](FIXED-MASK-RESIDUAL-TIME.md#3-removing-the-maximum-loss-term-on-reversing-paths)
and $\sum_j f_j^2\le p\|a\|^2$. Use the same argument
for the entire horizon if it is shorter than $N/16$.

For every remaining bin let $J$ be the steps in that bin
and its two neighbors. Use
\[
 \Lambda_h=\sum_{m\in J}R_{h,m},\qquad
 B_J=\sum_h\Lambda_h\sum_{m\in J}a_{h,m}^2 R_{h,m}
       +\sum_{m,t\in J}p_mp_t\|\theta_m-\theta_t\|^2
       +\sum_{m\in J}\|g_m\|^2 .
\]
By [the reciprocal-height calculation](RECIPROCAL-HEIGHTS.md#2-a-residual-time-partition)
and the global imbalance inequality,
$\sum_J B_J\le C_{\rm init}+C D_2(T)$.
Indeed all pairs have endpoint distance less than $N/2$
and the overlap of triples is at most three.
Apply the two discards of that calculation in the middle
bin using the **triple** cost and masses. The total weight
on $R_{j,k}<q\Lambda_j$ is at most $q B_J$ in the bin.
Of the remaining pairs at most $2/q$ need to be tested
against $f^2\ge\delta B_J$. Fix $q$ small and then
$\delta$ small and the step small, obtaining the stated
exceptional mass. We now have
\[
         B_J\le C f^2,\qquad \Lambda_j\le Cr,\qquad
                         \Lambda_l\ge c/\eta .                \tag{3}
\]

Let $\theta^*$ be the $p$-weighted mean on $J$.
The pair sum divided by twice the total mass gives
$\sum_J p_m\|\theta_m-\theta^*\|^2\le C\eta f^2$,
where the sum here is over steps of this triple.
In the first half of the preceding bin and last
half of the following bin choose pre-step states
$b,e$ within $C\eta f$ of $\theta^*$, possible by
averaging since each half carries at least $c/\eta$
mass. This gives the required neighborhood for a
sufficiently small constant $c$. Use $\mathcal I=[b,e)$,
$P=\sum_{\mathcal I} p_m\asymp1/\eta$ and let $\bar\theta$
be the weighted mean on $\mathcal I$. With
$x_m=\theta_m-\bar\theta$, Cauchy–Schwarz gives
\[
 \|x_b\|+\|x_e\|\le C\eta f,\qquad
 \sum_{\mathcal I} p_m\|x_m\|^2\le C\eta f^2,\qquad
 \sum_{\mathcal I}\|d_m\|^2\le C f^2.                           \tag{4}
\]
The last estimate follows from (3) since
$\sum_{m\in J} f_{h,m}^2\le\Lambda_h\sum_{m\in J}a_{h,m}^2 R_{h,m}$.

## 2. A sum of tangent gaps

Write $M_m=(m_{i,m})_{i\in I}$ for a margin vector and
$q_i(M)=\partial_i\Psi(M)=\beta_i/p$. Define
\[
                D(M,Y)=\Psi(M)+q(M)\cdot(Y-M)-\Psi(Y).
\]
It is nonnegative by [concavity in the margins](FIXED-MASK-RESIDUAL-TIME.md#1-exact-change-of-loss-and-clock).
On fixed masks the expansion in the parameters gives
\[
 D(M_m,M_t)=\Psi_m-\Psi_t+
              \frac{d_m}{p_m}\cdot(x_t-x_m)+E_{mt},\qquad
            |E_{mt}|\le B\|x_t-x_m\|^2                       \tag{5}
\]
with $B=2L+1$. Indeed the remaining terms are bilinear
products of the parameter differences with total
coefficient bounded using $\sum_i q_i=R/p\le1$.

Sum (5) on the entire square with weights $p_m p_t/P$.
The $\Psi$ terms cancel, and the error is $O(\eta f^2)$
by (4). The linear contribution is
\[
 -\sum_{\mathcal I} d_m\cdot x_m
     =\frac{\|x_b\|^2-\|x_e\|^2}{2\eta}
                  +\frac{\eta}{2}\sum_{\mathcal I}\|d_m\|^2 .
\]
Consequently
\[
 0\le\frac1P\sum_{m,t\in\mathcal I}p_m p_t D(M_m,M_t)
                            \le C\eta f^2.                    \tag{6}
\]

For every prefix $\mathcal A=[b,n)$ of $\mathcal I$,
sum the **two** nonnegative gaps in opposite directions
for $m\in\mathcal A$, $t\in\mathcal I$ with the same
weights. The linear part is
\[
 -\sum_{\mathcal A}d_m\cdot x_m+
   \frac{\sum_{\mathcal I} d_t}{P}\cdot\sum_{\mathcal A}p_m x_m
   -\frac{\sum_{\mathcal A}p_m}{P}\sum_{\mathcal I} d_t\cdot x_t .
\]
Here $\|\sum_{\mathcal I} d_t\|\le C f$ by the endpoints,
$\sum_{\mathcal A}p_m\|x_m\|\le C f$ by (4), and the
last sum has absolute value $O(\eta f^2)$ by the same
square telescope. Thus $\sum_{\mathcal A}d_m\cdot x_m
\le C\eta f^2$. The prefix square telescope now gives
$\sup_{b\le n\le e}\|x_n\|\le C\eta f$. This eliminates
the earlier square-root loss in controlling a **single**
pre-step, even when its clock mass is tiny. Moreover
$\sum_{\mathcal I}R_l\ge c/\eta$ by $R_j$'s upper sum
in (3) and $R\ge p/K$. The partner square sum in (3)
gives some pre-step with $|a_l|\le C\eta f$. The
uniform variation therefore gives the partner estimate
in (2) on the entire interval.

## 3. Logarithmic cost of a large normalized residual

For any input with $q_i(M)\ge q_i(Y)$, put $\lambda=
\log(q_i(M)/q_i(Y))$. Then
\[
           D(M,Y)\ge \lambda q_i(M)-q_i(M)+q_i(Y).            \tag{7}
\]
Indeed on decreasing just margin $i$ at $Y$ by $z\ge0$,
$p$ increases and $\beta_i$ increases by at most a factor
$e^z$. Integrate that upper bound on $q_i$ from zero to
$\lambda$ to obtain
$\Psi(Y-\lambda e_i)\ge\Psi(Y)-q_i(Y)(e^\lambda-1)$,
with $e_i$ the coordinate vector. Compare to the tangent
at $M$ for (7).

Choose $i\in I_j$ with $\beta_{i,k}\ge r/|I_j|$.
On at least half the $p$ mass of $\mathcal I$ we have
$R_{j,t}/p_t\le C\eta r$ by (3). For these $t$ the
ratio in (7) with $M=M_k,Y=M_t$ is at least
$c/(\eta p_k)$. Keep just these terms in (6), always
with first index $k$. It follows that
\[
                       c r\log(1/(\eta p_k))\le C\eta f^2 .
\]
This is (1). Notice that $0<r\le p_k\le1$.

## 4. Uniform suppression of the readout derivative

Take any $t$ in the half-mass set in §3.
Every margin on $I_j$ is strictly positive at $t$.
Write $s=\operatorname{sgn}(a_{j,k})$,
$\sigma_i=s y_i$, $u=s a_{j,t}$ and $v=-s a_{l,t}$.
Then $u\asymp a$ by the excursion bound and
$v>0$ since row $j$ has both labels and all its
mistakes must be offset. In particular $v\le C\eta f$.
Let $U_i=u z_{ji,t}$, $V_i=v z_{li,t}$,
$A=I_j$, $E=I_l\setminus I_j$. On the union,
$m_{i,t}=\sigma_i(U_i-V_i)$.

For **any** $m,n\in\mathcal I$,
\[
 0\le\sum_i(\beta_{i,m}-\beta_{i,n})(m_{i,n}-m_{i,m})
                                            \le C\eta f^2 .    \tag{8}
\]
All summands are nonnegative. Use the ordinary
unnormalized logistic improvement $-\ell$ instead of
$\Psi$ in (5), with $p=1$ in that identity, and sum the
two orders. The linear terms are bounded by
$(\|d_m\|+\|d_n\|)\|\theta_n-\theta_m\|$.
Use (4) and the uniform excursion bound for (8).

Set $D=1+\eta f^2$. For each $i\in A$,
$\beta_{i,m}m_{i,t}\le C D$.
Indeed if $\beta_{i,m}\le2\beta_{i,t}$ use the positive
logistic work bound. Otherwise use (8) on the difference
of the margins and $\beta_{i,m}[m_{i,m}]_+\le1$.
On $E$ we have
\[
                   |\beta_{i,m}-\beta_{i,t}| V_i\le C D .
\]
Here $V_i=|m_{i,t}|$. If the margin difference is at
least $V_i/2$ in absolute value use (8). Otherwise the
margins have the same sign and magnitude at least
$V_i/2$, giving the bound by exponential decay of the
difference of the logistic factors.

The signed sum of $\beta_{i,m} V_i$ over the full
partner mask has absolute value at most
$v|g_{l,m}|+C v\eta f\le C\eta f^2$, using (4) and
the uniform excursion bound. It follows that
\[
       s u g_{j,m}=-\sum_{i\in E}\sigma_i\beta_{i,t} V_i
                                             +O(D).            \tag{9}
\]
Indeed substitute $U_i=V_i+\sigma_i m_{i,t}$ on $A$
and bound the error of replacing $z_{ji,m}$ by $z_{ji,t}$
by $C u\eta f R_{j,m}\le C\eta f^2$ after pairing.
The leading term on the right of (9) is independent of $m$.
But $\sum_{\mathcal I}g_{j,m}=O(f)$ by the endpoints,
and the number of steps is at least $P\ge c/\eta$.
Take the ordinary average of (9), then subtract that
average. We get $|g_{j,m}|\le C(\eta f+D/a)$.
By (1), $D\le C\eta r a^2=C\eta f a$, proving (2).

## 5. When the partner derivative is small too

Fix any $\delta_0>0$. If at some $m\in\mathcal I$
\[
                  \sum_{i\in A}\beta_{i,m}U_i
                                      \ge\delta_0 r a^2,       \tag{10}
\]
then for every $n\in\mathcal I$,
\[
 |a_{l,n}-a_{l,m}|\le C_{\delta_0}\eta^2 f,\qquad
 |g_{l,n}|\le C'_{\delta_0}\eta f\quad(n+1\in\mathcal I).
\]
Indeed the signed sum in (10) with factors $\sigma_i$
is $O(\eta r a^2)$ by (2) and the uniform gate changes.
For small step each label therefore has a term with
$\beta_{i,m} U_i\ge c_{\delta_0} r a^2$.
As $\beta_{i,m}m_{i,t}\le C D$, both selected inputs
satisfy $\beta_{i,m}V_i\ge c'_{\delta_0}r a^2$ as well.
Thus $\beta_{i,m}z_{li,t}\ge c''_{\delta_0}a/\eta$.

For these inputs $[-m_{i,n}]_+\le C\eta f^2$ by (8)
against $t$, since a negative margin gives residual
at least $\omega_*/2$ while $\beta_{i,t}\le C\eta r$.
Choose the one label for which the change in partner
readout decreases its margin at fixed heights. Then
\[
   \beta_{i,m}|a_{l,n}-a_{l,m}| z_{li,t}
      \le \beta_{i,m}(m_{i,m}-m_{i,n})+
            C\eta f^2+C\eta f\,\beta_{i,m} z_{ji,t} .
\]
Indeed the hidden changes cost at most
$C\beta_{i,m} a\eta f\le C\eta f^2$ and the final
term bounds the tested readout change.
The weighted margin difference is at most $C D$.
Divide by $\beta_{i,m} z_{li,t}$, using
$z_{ji,t}/z_{li,t}\le 2v/u\le C\eta r$ by
$U_i\le V_i+m_{i,t}$ and the two contact bounds.
This proves the partner variation claim, and applying
it at adjacent times gives the derivative estimate.

## 6. Scope

For example, if the tested quantities
$\eta R_{j,k}|a_{j,k}|^2$ are uniformly bounded above
by a prescribed constant on a tail, then at a sufficiently
small fixed step (1) forces $D_2$ bounded, hence convergence
by [the two-reversal implication](RESIDUAL-PERSISTENCE.md#4-what-a-nonconvergent-reversing-pair-would-require).
This permits large readouts when residuals are small.
The theorem does not exclude the large values in (1)
or bound the jumps on all other intervals.

Independent AI review checked the normalized tangent
gaps and suggested the uniform derivative and two-contact
arguments. Run `python -B verify_o8_clock_excursions.py`
for finite checks of the gap inequalities, telescopes
and residual comparisons. The numerical replay checked 6,000 prescribed margin pairs,
15,664 pairs on actual fixed-mask segments and 1,132
prefix telescopes. The checks do not establish
the asymptotic estimates.
