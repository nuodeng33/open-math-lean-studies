# O8 — a correct-only row far from the origin

Use the simultaneous iteration on the coin-line data with
$L\ge4$, $0<\varepsilon\le1$. Write $B=2L+1$ and
$x_i=(1,p_i,c_i)$, $y_i=\operatorname{sgn}(c_i-p_i)$.
The following single-row result allows arbitrary other rows
and in fact arbitrary positive residual weights
$\beta_{i,k}$ with sum at most one. For the row in question
write $a,u$ for the readout and hidden vector,
$U_i=u\cdot x_i$, $z_i=[U_i]_+$ and $R=\sum_{z_i>0}\beta_i$.
Thus
\[
   a'=a+\eta\sum_i y_i\beta_i z_i,\qquad
   u'=u+\eta a\sum_{z_i>0}y_i\beta_i x_i .
\]

**Theorem.** There are constants $D,\eta_0>0$ depending only
on the finite grid such that the following holds on every
segment with $|a_k|\le H$ including its endpoints, $H>0$,
$0<\eta<\eta_0$. Suppose initially $a_0\ne0$ and
\[
       \|u_0\|\ge D H,\qquad
       y_i a_0>0\quad\text{whenever }U_{i,0}>0 .               \tag{1}
\]
Then the readout keeps its sign, $|a_k|\ge |a_0|/2$, and
\[
                    \sum_k\eta |a_k|R_k\le C H .               \tag{2}
\]
There is no restriction on initially inactive gates, including
their negative depths. Later inputs of the wrong label may
turn on. The bound on the readout is a hypothesis, not a
conclusion.

In particular, on an infinite segment with both readouts
bounded at width two, a surviving correct-only row cannot
have arbitrarily large hidden norm at such times. Section 4
makes the implication for the remaining switch charges precise.

## 1. Reduction to the first opening

Call an input correct if $\epsilon_i=s y_i=1$ with
$s=\operatorname{sgn}a_0$, and wrong otherwise. Put
$A_k=s a_k$. As long as no wrong input is active, $A$
is nondecreasing and all gate increments are nonnegative
because the input inner products are positive. We bound
the total movement on this prefix by the readout increments.

Write $w_k=\eta A_k R_k$ and $V_n=\sum_{k<n}w_k$ while
$A_k>0$. Up to and including the step of the first wrong
opening, every activation positive at step $k$ gains
at least $w_k$, and every gate increases by at least $w_k$.
If the row is initially dead all assertions are immediate.
Otherwise, for any input let $b_{i,k}=\eta A_k\beta_{i,k}\mathbf1_{\{U_{i,k}>0\}}$.
From its first activation onward its pre-step gate is at
least $\sum_{l<k}b_{i,l}$, by positivity. Therefore
\[
   \sum_i\Big(\sum_{k<n} b_{i,k}\Big)^2
    \le 2\sum_{i,k<n} b_{i,k} z_{i,k}
               +\sum_{i,k<n}b_{i,k}^2
    \le H^2+\eta H V_n .
\]
Here $2\sum_i b_{i,k} z_{i,k}\le A_{k+1}^2-A_k^2$.
Cauchy–Schwarz gives $V_n\le C_0 H$ for a grid constant
$C_0$. The same bound holds forever if no wrong gate opens.

If there is a first opening, reset at its **pre-step**.
The new hidden norm is at least $(D-BC_0)H$ and one
initially off wrong gate $k$ satisfies
\[
                      -B^2\eta A_0\le U_{k,0}\le0              \tag{3}
\]
in the reset notation. All active gates are still correct.
The reset $A_0$ is at least the original magnitude.
In what follows put $D_1=D-BC_0$. We choose $D_1$ large
after fixing the other geometric constants.

## 2. Initially negative correct inputs

From the reset retain every prefix ending at or before
the first state with $A_n\le0$ or $V_n\ge4H$, including
the step entering that state. Thus on all its pre-steps
$0<A_i\le H$, and $V_n\le5H$ at step size at most one.
All hidden displacements have norm at most $B V_n$.
With $v=(0,-1,1)$, the signed increments satisfy
$\Delta u\cdot (s v)\ge\eta A R$. Thus
\[
          V_n/\sqrt2\le\|u_n-u_0\|\le B V_n .
\]
Use the weights $b_{i,l}$ of §1 and their prefix sums
$w_i(n)=\sum_{l<n} b_{i,l}$. Put
\[
 E_n=\sum_{\epsilon_i U_{i,0}\ge0}w_i(n)|U_{i,0}|,\qquad
 F_n=\sum_{\epsilon_i U_{i,0}<0}w_i(n)|U_{i,0}| .
\]
Since all wrong gates start off, $F_n$ involves only
initially negative correct inputs.

**Claim.** For every specified $\nu>0$, by choosing $D_1$
large enough and the step small enough, uniformly on these
prefixes,
\[
                F_n\le \nu(E_n+A_0^2+V_n^2).                  \tag{4}
\]

Choose a large fixed $J>5B^2+1$. Call a point near if
$|U_{i,0}|\le JH$. All initially negative inputs ever
activated on this prefix are near by the displacement
bound. The near input vectors have span of dimension
at most two. Otherwise a basis of three from the finite
grid bounds $\|u_0\|\le C JH$, excluded by taking $D_1$
large. In $(p,c)$ coordinates the near points are therefore
collinear if there are at least two, since the first
coordinate of every input is one. They include $k$.

If any near correct input $x$ is initially active, then
every near correct input $z$ lies on the ray from $k$
through $x$. Indeed the signed affine label functional
$s(c-p)$ is negative at $k$ and positive at both $x,z$.
Writing $z=k+t(x-k)$ therefore gives $t>0$. Since
$U_{x,0}>0\ge U_{k,0}$, we have $U_{z,0}\ge U_{k,0}$.
This proves $F_n\le B^2\eta A_0 V_n$ in this case.

Otherwise let $x$ be the first near correct input to
become active, if any, on the pre-steps. Until then
all correct activations have initial height greater than
$JH$. Wrong increments only decrease the gate at $x$,
so
\[
             |U_{x,0}|\le B^2 E_n/(JH).
\]
The statement includes a possible initial zero at $x$.
By collinearity all near input heights are now bounded
in absolute value by
$C(B^2\eta A_0+B^2 E_n/(JH))$ using $k,x$ as the two
points. The coefficients are bounded by the finite grid,
independently of $J$. If no such $x$ occurs, $F_n=0$.
Consequently in all cases
\[
                  F_n\le C(\eta A_0 V_n+E_n/J)
\]
by $V_n\le5H$. This proves (4).

## 3. A uniform bound on the stopped prefix

Write $T_n=\sum_{l<n}(\Delta A_l)^2$,
$P_n=\max_{l\le n}|A_l|$. The exact paired square identity
and the two bounds for hidden displacement give
\[
 \begin{split}
 A_n^2&=A_0^2+2(E_n-F_n)+\|u_n-u_0\|^2+
                        T_n-\sum_{l<n}\|\Delta u_l\|^2,\\
 P_n^2&\le A_0^2+2E_n+B^2 V_n^2+T_n,\\
 \sum_{l<n}\|\Delta u_l\|^2&\le B^2\eta P_n V_n .
 \end{split}
\]
For the second line apply the first at every earlier
endpoint and use monotonicity of the sums on its right
after dropping negative terms. For the third use
$\|\Delta u_l\|\le B\eta A_l R_l$ and $R_l\le1$.
Take $\nu$ small and then the step sufficiently small.
Using (4) and $2P_n V_n\le P_n^2+V_n^2$ proves
\[
                A_n^2\ge A_0^2/2+V_n^2/4+E_n+T_n/2 .          \tag{5}
\]
An exit with $V_n\ge4H$ is impossible. At an exit to
$A_n\le0$, the final negative readout increment is bounded
in absolute value by $\eta B^2 V_n$ in its negative part:
every active wrong gate was initially off and has height
at most $B^2 V_n$. The new magnitude is at most that
negative part, contradicting (5). Thus no exit occurs.
Adding the first prefix bound proves (1)–(2).

## 4. Application to two bounded readouts

Take $H\ge1$, width two and positive diversity with both
rows surviving forever and $\|a\|\le H$ on the tail under
consideration. Use a sufficiently small fixed step also
for the following earlier results and exclude finite-time
zeros as usual.

If (1) occurs on one of the rows, its readout stays
bounded away from zero and positive in its orientation,
and its hidden vector stays bounded by (2). Its active
residual sum over time is finite by the lower bound for
its readout. This is impossible if the whole trajectory
is bounded because the training logits would be bounded
and the row remains live. In the unbounded case, the
[one reversing companion result](SQUARE-SUMMABLE-RESIDUAL-ERRORS.md)
requires an unbounded eventual-sign unit almost surely,
since there is now at most one infinitely reversing row.
Such a unit eventually enters the
[permanent cone](SIGN-LOCK-AND-ACTIVE-RESIDUAL.md)
with unbounded readout, again impossible. This proves
exclusion of (1) here, up to a null set. The argument
uses (1) at countably many possible integer times.

Choose the threshold $t_s$ in the
[mixed switch estimate](MIXED-SWITCH-INTERVALS.md)
small enough that $m=\log(\omega_*/t_s-1)> 4B D H^2$.
Write $j$ for a pure switch row and $l$ for the other.
Almost surely on these bounded-readout paths,
\[
 \|u_j\|<DH,\quad \operatorname{sgn}(a_j)=\operatorname{sgn}(a_l),
 \qquad |a_l|z_{li}> 3m/4\quad\text{at every active $i$ of $j$}.
\]
Indeed the margins there exceed $m$ and the contribution
of $j$ itself costs at most $B D H^2$. In particular
$\|u_l\|>DH$, so $l$ has an active wrong input, as
otherwise it too satisfies (1). Such an input has
nonpositive margin, since the two signs agree. Hence
$R_l\ge\omega_*/2$. These conditions are necessary at
**every** remaining pure switch, without a lower bound
on either readout.

Thus the charge left by that estimate is confined to
a bounded hidden row entirely covered at large margin
by a same-sign partner that itself activates both labels.
This argument alone does not control the sum of the
squared readout magnitudes at these switches.

## 5. Verification

Independent AI review checked the collinearity argument,
the signs and the application to bounded readouts.
Run `python -B verify_o8_correct_only_large_row.py`.
It checks 1,568 collinear configurations and exact square
identities on 280 prefixes of 20 prescribed residual
segments, including 228 mixed steps. The examples illustrate
the estimates. The uniform constants are supplied by
the proof, not measured from these segments.
