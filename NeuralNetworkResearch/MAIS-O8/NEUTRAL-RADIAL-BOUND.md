# O8 — equal neutral slopes by projection to the next change

Use the [one-live endpoint](REVERSAL-ENDPOINTS.md) and
[alternation theorem](ALTERNATION-AND-NULL-FAST-LIMITS.md)
at any fixed $L\ge4$, $0<\varepsilon\le1$. Consider a tail
with just one recurrent training gate $X$. Other tied gates
may have fixed statuses. Orient the readout by the label of
$X$, calling the result $b$, and change all labels by the
same sign. The zero-logit gradients on the two masks are
\[
 k_1=k_0+\tau X,\qquad \tau=\omega_X/2,\qquad
                         X\cdot k_0<0<X\cdot k_1.
\]
Put $c_i=X\cdot k_i$, $K_i=\|k_i\|^2$, $q=Q_\infty-1$
and $\kappa=1-q>0$. The gradients are independent. In
fact collinearity forces both to be multiples of $X$.
Their inner products with the original separator
$(0,-1,1)$ multiplied by the label of $X$ are strictly
positive, so those multiples would both be positive.

**Result.** Assume $\eta^2 K_0=\eta^2 K_1=2\kappa$.
At sufficiently small fixed positive step there is no
such alternating convergent tail with infinitely many
changes of gate status. Thus these neutral cases have
null basin among infinite readout reversals under any
absolutely continuous initialization. This generalizes
[the particular neutral calculation](NEUTRAL-OPPOSITE-SLOPES.md)
without a sign condition on $k_0\cdot k_1$ or on the
quadratic logistic correction.

## 1. Uniform pair estimates

Fix a strictly alternating convergent tail off the earlier
null sets. Put $w=u-u_*$ and
\[
                V=\tfrac14\sum_j\omega_j[u_*\cdot x_j]_+x_j .
\]
Any mask used fixes the limit at zero readout and
$k_i\cdot u_*=X\cdot u_*=0$. Thus $u_*$ lies on one of
two rays. On each feasible ray $Q_\infty=2-\eta^2 K_0/2$
fixes its scale. In particular
\[
 \|u_*\|\asymp\eta^{-1/2},\qquad
 \|V\|\le C/\sqrt\eta,\qquad V\cdot u_*=Q_\infty/\eta .
                                                               \tag{1}
\]
Throughout, positive constants $c,C$ can change from line
to line. They can be chosen independently of sufficiently
small $\eta$, although how late one goes on a tail can
depend on the trajectory and fixed step. Little-oh estimates
refer to that fixed step.

At positive starts write $b=P>0$, $b'=-N<0$,
$d=P-N$, $R=P+\|w\|$, $U=P R$. A subscript $+$ means
the next positive start. The positive step moves the
gate away from zero, so each pair of pre-steps has a
single mask $i$. Put $T=\sum b_j^2$ from this start
to infinity, including this start. This is finite.

### A scalar with the absolute value removed

Put
\[
 g=k_i-c_i X/\|X\|^2,\quad r=\|g\|^2>0,\quad
 h=c_i^2/\|X\|^2,\quad z=X\cdot w,\qquad
 Z=\eta c_i z/\|X\|^2,\quad Y=d-Z .
\]
The vector $g$ is independent of the side. Equal norms give
$c_1=-c_0$ so $h$ is constant and $Z$ is proportional to
$|z|$. Write $Q_k$ for the actual mean-value coefficient
$b'=(1-Q_k)b+\eta H(u)$. At the positive start
$H=k_i\cdot w$ and $Y=(2-Q_k)P+\eta g\cdot w$.
Ratios of successive magnitudes are bounded above and
away from zero on this tail by the
[scalar recurrence](SINGLE-TIE-AND-PERSISTENT-RAY.md#1-local-equations).

The pair equations are
\[
\begin{split}
 w_+-w &=\eta k_i d-\eta(P^2+N^2)(V+o(1)),\\
 P_+ &= P+\kappa d+e_P,\\
 Y_+ &= Y+(\kappa^2+\eta^2 r)d+e_Y,\\
 Z_+ &= |Z+\eta^2 h d+e_Z|.
\end{split}                                                     \tag{2}
\]
Initially all three errors are $o(P)$. To see this,
the single hidden increment is $\eta b k_i-\eta b^2(V+o(1))$
and $Q_k=Q_\infty+2\eta V\cdot w+O(\eta\|w\|^2+b^2/\eta)$
by the logistic expansion. Insert $\eta H=d-(2-Q_k)P$
and $H'-H=k_i\cdot(u'-u)$ into
$P_+=(Q_{k+1}-1)N+\eta H'$, using neutrality.
The last equations follow by subtraction for $Y$ and
the signed gate update before taking the absolute value.
A change requires $Z+\eta^2 h d+e_Z\le0$. Without a
change, $d_+=(1+\kappa^2+2\kappa)d+e_Y+e_Z$.

### Two applications of the same comparison

We first show $d=o(P)$, and then bound $d$ on a smaller
scale. Let $E$ be a positive threshold at each pair.
In the first application suppose all three errors, and
in the second only $e_Y,e_Z$, are at most $\xi\eta^2 E$,
for a sufficiently small fixed data constant $\xi$.
The threshold will be either $\delta P$, with $0<\delta\le1$
fixed, or a multiple of $U$ with $U_+/U\to1$.

If $d\ge E$, no change is possible. On a same-side
pair $d$ grows by at least a factor $1+3\kappa/2$
for small $\xi$. Since $d<P$, $P_+/P\le1+5\kappa/4$
in the first application, and in the second the threshold
ratio is arbitrarily close to one. The condition
perpetuates itself, contradicting $d\to0$.

If $d\le-E$, same-side pairs grow $|d|$ by that factor
and decrease $P$. The decrease of $P$ here and in the invariant comparison below
is needed and asserted only in the first application.
Thus the negative threshold condition holds until the
next change. Just before that change
$Z\le\eta^2(h+\xi)|d|$, so in particular
\[
                        -Y\ge E,\qquad Z\le -Y/2 .
\]
These last two conditions alone are forward invariant
through *all* pairs on a sufficiently late tail:
$d=Y+Z\le Y/2<0$ and $|d|\le -Y$, so $P_+\le P$ in the first application and
$-Y_+\ge(1+\eta^2 r/4)(-Y)$. Also
$0\le -\eta^2 h d-e_Z\le\eta^2(h+\xi)(-Y)$,
hence $Z_+\le\max(Z,\eta^2(h+\xi)(-Y))\le-Y/2$.
Choose $\xi<\min(r,h,K_0)/16$ and $\eta$ sufficiently
small throughout. In the second application use also
$U_+/U\le1+\eta^2 r/8$. This perpetual growth
contradicts $Y\to0$.

For the first application the error premise holds for
every fixed $\delta$ on a sufficiently late tail.
Consequently $d=o(P)$, $P_+/P\to1$ and $U_+/U\to1$
since $w_+-w=o(P)$. Now
\[
 |e_P|\le C\sqrt\eta\,U,\qquad |e_Y|+|e_Z|\le C\eta^{3/2}U .
\]
More precisely
\[
 e_P=4\eta P V\cdot w+\eta^2 P^2 k_i\cdot V+o(U),\quad
 e_Y=\kappa e_P-2\eta^2P^2 g\cdot V+o(U).
\]
For the first formula insert $w'=w+\eta P k_i+O(P^2)$
in $Q_{k+1}$. For the second use $Q_{k+2}-Q_k=o(R)$.
For $e_Z$ use the first line of (2) directly. In particular
$e_Z$ has no term from the change of side.

For $E=C_0\eta^{-1/2}U$ with $C_0$ sufficiently large
the $Y,Z$ errors meet the premise of the second application.
Only $U_+/U$ matters for the growth of the threshold here.
We conclude
\[
   |d|\le C\eta^{-1/2} P R,\qquad
   |P_+-P|\le C\sqrt\eta\,P R,\qquad
                 |k_i\cdot w|\le C\eta P .                   \tag{3}
\]
The last bound uses $d=o(P)$ and the scalar identity for
$H$, taking the tail far enough at the fixed step.

## 2. A bound at all starts from the next mask change

Let $P^*$ be the maximum of the present and future positive
amplitudes, attained since they tend to zero. We claim
\[
              \|w\|\le C(\sqrt\eta\,T+\eta P^*).              \tag{4}
\]
Summing the hidden steps against $u_*$ gives
$u_*\cdot w=(Q_\infty+o(1))T$. At the **last** start
$j$ of a run, $X\cdot w_j=o(P_j)$ since the next start
changes side and $w_{j+}-w_j=o(P_j)$. Write $w_j^\parallel$
for the orthogonal projection onto $u_*^\perp$. The two
independent linear forms $X,k_i$ in that plane and (3)
give $\|w_j^\parallel\|\le C\eta P_j$. By (1) the remaining
component has magnitude at most $C\sqrt\eta\,T_j$.

From any start up to this last start of its run, project
the first line of (2) orthogonally to $k_i^\perp$. The
term involving $d$ disappears and all remaining increments
sum in norm to at most $C\sqrt\eta\,T$. For the component
along $k_i$ use (3) at the current start. This proves (4)
without any bound on the length of the run.

We next have, on a sufficiently late tail for sufficiently
small step,
\[
                             T\ge P^*.                         \tag{5}
\]
If $T<P^*$ at some late start then (4) bounds every
subsequent $R$ by $C P^*$. Start at a future maximum
(including the current start) and stop the first time
the positive amplitude is below $P^*/2$. Before this
stop, $P^*\le2P$, so by (3)
\[
            P^*/2\le\sum |P_+-P|\le C\sqrt\eta\,T .
\]
The constants in (1)–(4) are uniform at small step.
Thus this is impossible. This proves (5).

## 3. The radial part has a strict sign throughout every run

At a last start $j$ as above, with $\Pi_i$ denoting projection
onto $k_i^\perp$, we have
\[
 (\Pi_i V)\cdot w_j
 =\frac{V\cdot u_*}{\|u_*\|^2}(Q_\infty+o(1))T_j
          +O(\sqrt\eta P_j)\ \ge cT_j .
\]
The positive radial coefficient is bounded below by (1).
For earlier starts of that run,
\[
 (\Pi_i V)\cdot(w-w_+)=
        \eta(P^2+N^2)(\|\Pi_i V\|^2+o(1))\ge c(P^2+N^2),
\]
because $\Pi_i V$ retains the radial component.
Adding from the current start to the last gives
$(\Pi_i V)\cdot w\ge cT$. Restoring the $k_i$ component
costs $O(\sqrt\eta P)$ by (3). We conclude
\[
                  V\cdot w\ge cT,\qquad P+\|w\|\le C T .      \tag{6}
\]
The same estimates with this pair's $T$ hold at the middle
vertex: $N/P\to1$ and the increment in $V\cdot w$ is at
most $C\sqrt\eta P$ in magnitude by the hidden update.
The constants are uniform for small step.

For either pre-step write $V_b$ for the actual mean-value
vector, so $\Delta u=\eta b k_i-\eta b^2 V_b$, $V_b\to V$.
Expanding the squared distance to the limit gives exactly
\[
\begin{split}
 \Delta(\|w\|^2+b^2)
   &=(b+b')^2+
        (2Q_k-4+\eta^2 K_i)b^2-2\eta b^2 V_b\cdot w\\
   &\hspace{8mm}-2\eta^2 b^3 k_i\cdot V_b+\eta^2 b^4\|V_b\|^2 .
\end{split}
\]
Here $Q_k$ is the actual scalar coefficient at this pre-step.
The constant part of the parenthesis vanishes at neutrality.
By the expansion for $Q_k$, the right side is at least
\[
       (b+b')^2+2\eta b^2 V\cdot w
           -C\eta^{3/2}|b|^3+o(b^2 T).
\]
By (6) this is strictly positive at all sufficiently late
steps for sufficiently small fixed $\eta$. That contradicts
convergence to the limit. This argument did not need to know
either sign of $k_i\cdot V$.

## 4. Checks

Two independent AI audits checked the comparisons and
projection argument. Run `python -B verify_o8_neutral_radial.py`
with mpmath. The replay checked 972 rational cone
inequalities, including 648 with nonpositive mutual
product. At the length-five ray $(48,-5,-16)$ it checked
270 distance identities and 90 pair expansions at 120
decimal digits, including 45 side changes. These are
perturbations at a true neutral endpoint. They do not
simulate infinitely many changes or certify a step cutoff.
