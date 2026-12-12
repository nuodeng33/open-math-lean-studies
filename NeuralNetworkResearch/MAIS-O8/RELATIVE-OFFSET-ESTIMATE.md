# O8 — relative changes of a large positive offset

Use one training row with real readout $a$, hidden vector
$u$, $z_i=[u\cdot x_i]_+$ and prescribed moving output
offsets $l_i$, as in [the additive forcing argument](ADDITIVE-REVERSAL-CHARGE.md).
Here the word positive refers to the sign of $y_i l_i$.
In particular $\beta_i=\omega_i/(1+\exp(y_i(l_i+a z_i)))$.
Use the actual simultaneous update on this row, with no
finite-time readout zero. Write $I=\|u\|^2-a^2$.

**Lemma.** Fix $D\ge1$ and $M\ge1$. On a finite segment
assume at all states
\[
       |a|\le DM,\qquad [-y_i l_i]_+\le DM^2
\]
and on each step $l'=\alpha l+e$ with $1/2\le\alpha\le2$.
The multiplier is a common scalar across the inputs.
Put
\[
 U=M^2|\alpha-1|+\|e\|_\infty+
                              \eta\sum_i\beta_i |l_i|.
\]
If $\sum U\le DM^2$, then for all sufficiently small
fixed positive steps depending only on $D$ and the data,
\[
     I_{\rm end}-I_{\rm start}
          +c_*\sum((\Delta a)^2+\|\Delta u\|^2)
                                     \le C_D\eta M^2 .          \tag{1}
\]
Here $c_*>0$ can be taken independent of $D$. There is
no upper bound on positive signed offsets. Thus even
$\sum\|\Delta l\|_\infty$ can greatly exceed $M^2$.
We give the changes to the [finite partner estimate](DOMINANT-ACTIVATION.md#21-one-arbitrary-partner-on-a-finite-interval)
in detail.

## 1. High scalar bands

Use $Q=(\Delta a)^2+U$ in the
[single-row high proof](ADDITIVE-REVERSAL-CHARGE.md#2-large-readouts-with-a-different-threshold-on-each-wrong-gate).
Use $h$ here for the starting magnitude in that proof,
so $h\le DM$. On a segment with $\sum Q\le\delta h^2$,
the sum of $|\alpha-1|$ is at most $\delta D^2$.
Choose $\delta$ small depending also on $D$, so each
subproduct lies in $[0.9,1.1]$, using
$|\log\alpha|\le2|\alpha-1|$. At every state,
\[
        l_i=\theta l_{i,0}+e_i^*,\qquad
        0.9\le\theta\le1.1,\qquad |e_i^*|\le2\delta h^2.      \tag{2}
\]

For clarity, use the same shifts $d_i=4|l_{i,0}|/h$
and common sign $s$ with pre-step range
$h/2\le|a|\le5h$. Denote by $D_{\rm mov}=\sum\eta|a|R$
the active movement clock, $R$ the row's active residual.
The bound on absolute variation of the offsets in that
high proof is used as follows.

* In the displacement estimate and final signed-increment
  lower bound, terms weighted by the starting offset
  are controlled by
  \[
     \sum_{k,i}\eta\beta_{i,k}|l_{i,0}|
     \mathbf1_{\{z_{i,k}>0\}}
           \le C(\delta h^2+\delta h D_{\rm mov}).
  \]
  This follows from (2), the budget and the pre-step
  lower bound. On correct gates not in the large correct
  class the bound by $bh+2|l_i|/|a|$ uses the actual
  offset and is unchanged. Hence the displacement
  argument, including its iteration through new inputs,
  gives the same estimate with adjusted data constants.
* When a wrong gate exceeds $d_i+\rho h$,
  \[
   |a|z_i-|l_i|>0.9|l_{i,0}|+(\rho/2-2\delta)h^2 .
  \]
  Its residual is bounded below. The correct terms with
  $|a|z_i\ge2|l_i|$ still have the exponential tail
  bound, and all others cost $C\sum_i\beta_i|l_i|/h$ in
  the upper bound for signed readout speed. The shifted
  maximum changes by at most $5B^2\eta h$ since the
  shifts themselves are fixed.

Thus the displacement and rise-and-fall bounds (2)–(4)
of that proof hold, choosing the small thresholds there
and then reducing $\delta$ for (2) above. Its geometric
band summation with a possible terminal band bounded by
$DM$ gives, for a fixed data threshold $h_0$,
\[
 \sum_{\rm high}\|\Delta u\|^2\le C_D\eta(M^2+\sum Q),
 \qquad h_0\sum_{\rm high}\|\Delta u\|+h_0^2 N_H
                      \le C_D(M^2+\sum Q),                    \tag{3}
\]
where $N_H$ counts the selected high pieces. As in the
finite partner proof a last interrupted increasing string
can use its final starting square at most once.

## 2. One-sided control of the scalar envelope

Use the clipped envelope of
[the low-band proof](ADDITIVE-REVERSAL-CHARGE.md#3-bounded-readouts-and-the-envelope),
with $H=4h_0$, fixed $\lambda,K,\mu$ there,
$\mathcal L(l)=\sum_i\omega_i f(y_i l_i)$,
$f(x)=\log(1+e^{-x})$, and
\[
  G(b,u,l)=\mathcal L(l)-\mathcal L(l+b z),\qquad
  P=\max_{|b|\le H}
     \left(G(b,u,l)-\lambda(b-\operatorname{clip}_H(a))^2/2\right).
\]
We have $-\lambda H^2/2\le P\le\log 2+DM^2$ by trial
zero and nonnegativity of loss. At any fixed hidden
position, for any trial $b$, set $b'=\min(1,\alpha)b$.
Then
\[
 G(b',u,l')\ge G(b,u,l)-C_D M^2|\alpha-1|-2\|e\|_\infty .      \tag{4}
\]
To prove this, treat $e$ last by the Lipschitz bound.
For $\alpha\le1$,
\[
   0\le f(\alpha x)-\alpha f(x)\le (1-\alpha)\log 2 .
\]
Use convexity for the upper bound and monotonicity of
$f(x)/x$ for $x>0$ for the lower bound, extending by
$f(-x)=x+f(x)$ and the case zero. Consequently the new
gain is at least $\alpha G-(1-\alpha)\log2$. Use the
upper bound on $G$ for the conclusion. For $\alpha>1$,
the baseline loss can decrease by at most $(\alpha-1)/e_{\rm nat}$
where $e_{\rm nat}=\exp(1)$, by the derivative at
nonnegative signed offsets, and increases on negative
ones. The trial loss can increase only on negative
signed offsets, by at most $DM^2(\alpha-1)$. This
proves (4) without a bound on the trial logit.

At a low step use the old maximizer as in the low-band
proof through the hidden update and the change of the
penalty center. Then apply (4) at the new hidden vector.
The further penalty cost is at most $2\lambda H^2|\alpha-1|$.
Thus its estimate (5) holds with the offset charge there
replaced by $C_D U/\eta$. The separate argument for
$(ag)_-$ and the estimates for the hidden step use
only the actual $\sum_i\beta_i|l_i|$, already included.

At high steps apply (4) successively to the trial obtained
from the **initial** maximizer of each selected piece,
also charging $BH\|\Delta u\|$ for the hidden change.
Compare the quadratic penalty only at the two outer
endpoints of each piece. We obtain
\[
        P_{\rm start}-P_{\rm end}
          \le C_D\sum U+BH\sum\|\Delta u\|+2\lambda H^2 .
\]
Only this direction is needed for the increase of
$I-K\eta(P+\mu\operatorname{clip}_H(a)^2)$.

## 3. Complete low blocks and summation

For the complete-block proof keep the original residual
length $T\le\sum R\le T+1$. With $Z=U/\eta$, the same
preliminary inequality on any sequence of violating
blocks gives
\[
        \sum(g^2+|ag|+Z)=O_D(h^2 T)
\]
where $h\le H$ is the maximum low pre-step magnitude.
Here $g=\Delta a/\eta$ and $H$ is the fixed scalar
threshold, independent of the outer $M$. The coefficient
of $Z$ in the desired block bound is first taken larger
than that in the one-step estimate with the same slack
as in the original proof. As $T\to\infty,\eta T\to0$,
$\sum U=o(1)$ on such blocks. Thus $\sum|\alpha-1|$
and $\sum\|e\|_\infty$ tend to zero. Formula (2) with
factor $1+o(1)$ and additive error $o(1)$ follows by
the same product argument. Bounded initial offsets
freeze uniformly, and divergent ones stay uniformly
divergent with unchanged sign. Their integrated residual
is $o(T)$ because $\sum\beta_i|l_i|$ on the block is
$O_D(h^2 T)$. The original limiting hidden gain proof
therefore applies. In the comparison at an active wrong
gate with $|a|z_i>2|l_i|$ somewhere, a nonzero or
divergent initial offset has relative variation $o(1)$,
while a vanishing offset stays $o(1)$ absolutely. Thus
the same heavy and light alternatives hold. Incomplete
blocks need only the one-step estimate.

Consequently (6) of the low-band proof still holds with
a fixed positive coefficient of both the squared readout
and squared hidden increments, after scaling by $\eta^2$,
and error $C_D\eta U$ per step. The coefficient can be
fixed independently of $D$ since increasing the offset
penalty and decreasing the step suffice. Combine with
(3), the one-sided envelope cost on the high pieces
and the exact imbalance identity, as in the finite partner
proof. The outer endpoint envelope bounds cost
$O_D(\eta M^2)$. This gives the right side
$C_D\eta(M^2+\sum Q)$ in (1), with a fixed positive
coefficient on the left. Absorb $C_D\eta\sum(\Delta a)^2$
and use $\sum U\le DM^2$. This proves (1).

## 4. A shallow wrong activation as the offset source

On a two-row segment take $A=\|(a_1,a_2)\|\le DM$ at
all states. Suppose at the start row $j$ has
$|a_j|\ge cM$ for fixed $c>0$, $\|u_j\|\ge D_{\rm mac} DM$
and $W_j\le\gamma|a_j|$, with $D_{\rm mac},\gamma$ from
[the finite wrong-gate bound](MACROSCOPIC-WRONG-GATE.md#1-a-one-row-finite-estimate).
Apply that bound with cap $DM$ to get a fixed sign,
$|a_j|\ge cM/2$ and
\[
   \sum|\Delta a_j|+\sum\eta |a_j|R_j\le C_D M,\qquad
                                  W_j\le C_D M
\]
throughout, the last inequality by displacement. Thus
$\sum\eta\sum_i\beta_i z_{ji}\le C_{c,D}M$: the wrong
part costs at most $C_D M\sum\eta R_j$, and subtracting
it from the correct part gives the oriented readout
increment sum.

If $\max|\Delta a_j|\le cM/4$, set $l_i=a_j z_{ji}$,
$\alpha=a'_j/a_j$ and $e_i=a'_j(z'_{ji}-z_{ji})$.
Then $1/2\le\alpha\le2$, the negative signed offsets
are bounded by $C_D M^2$, and $\sum U\le C_{c,D}M^2$.
Indeed the multiplicative part costs at most
$(2M/c)\sum|\Delta a_j|$, the additive part at most
$BDM\sum\|\Delta u_j\|$ and the residual part is
bounded by the last display and the weighted-gate
estimate. Increase the fixed constant in (1) accordingly.
The partner therefore obeys (1) at scale $M$ regardless
of the size of row $j$'s positive signed logits.
Row $j$ itself has $\sum\|\Delta u_j\|^2=O_D(\eta M^2)$
by its movement bound, giving the analogous joint
upper estimate by the imbalance identity.

## 5. Checks

Independent AI review checked the high-band shift,
the scaled trial readout, the low-block assumptions
and the dependence on the dominant row. Run
`python -B verify_o8_relative_offset.py`. The
[finite replay](verify_o8_relative_offset.py) checks
18,900 one-sided gain comparisons in floating point
and 1,440 exact multiplier and error prefixes. It
tests the changed scalar inequalities only.
