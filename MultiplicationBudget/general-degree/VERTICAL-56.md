# What a quartic slope escaping to infinity must do at 56

Use [TILT-WINDING-56](TILT-WINDING-56.md) §1. Take the full high block
$h=(N_6,\ldots,N_{54})$ and write $(D,A,B)=(N_5,N_4,N_3)$.
Consider actual programs tending to finite centered targets, with
$$
             |t|\longrightarrow\infty,\qquad u/t\to r\in\mathbb R .
$$
This includes every vertical limiting plane in TILT-WINDING-56
having $W_0=0,T_0\ne0$. Indeed along the approximating sequence
choose bounded low triples on the planes and use the three free
lowest readouts. We may take Grassmannian limits $V_i^\infty$
of the first spaces, in their fixed dimensions. If any one of
these spaces contains $\Pi_5$, then **all** triples $(D,A,B)$
at this same $h$ are in the closed image of this history.
Simply add approximating vectors by the final readout.

## 1. An exact relation for the fifth space

Put $R=[N^{1/4}]_+$ at each program. Its coefficients are
bounded since they only use rows down to 42. Use the actual
fourth pivot $H$, of degree 10 or 9 respectively. In either
history let $T=H'W_0$ denote the first fourteen, where
$H'\in H+V_3$ is its actual first input. The second input
is a monic quartic in $Q+\Pi_2$ at 56 or a monic five in
$L-jQ+\Pi_2$ at 57. We will shift this second input by a
constant to $W=W_0+\lambda$. In this note $W_0$ denotes
an input polynomial, separately from the homogeneous coordinate
in TILT-WINDING-56.

There are real $\lambda,\delta$ such that, with
$J=[H'/W]_+$,
$$
       R-H'W-\delta J\in V_3,\qquad
       V_5=V_4+\langle R-\delta J\rangle .                          \tag{1}
$$
To see this write the two terminal operands
$F=T^2+T v_1+w_1$, $G=T^2+T v_2+w_2$ where
$v_i\in V_4,\ w_i\in V_4^2$, using the linear span for the square.
Free shifts on $T$ are included in the $v_i$. The high part
of the fourth root is
$$
 R=T+\frac{v_1+v_2}{4}
   +\left[\frac{(w_1+w_2)/4-3(v_1^2+v_2^2)/32+v_1v_2/16}{T}
          \right]_++\Pi_2 .
$$
Indeed the third-order terms have cap $14-3\cdot4=2$,
and the final readouts make no contribution. Absorb the
$H'$ coefficient of $(v_1+v_2)/4$ by $\lambda$.
In the numerator only the $H'^2$ coefficient $\delta$ matters
above degree two after division. Replacing $W_0$ by $W$
in $H'/W_0$ changes the quotient by degree at most two.
This proves (1), and at 56 also proves
$(H'W)_{14,\ldots,7}=R_{14,\ldots,7}$ since $\deg J=6$.

## 2. The real fourth-product inequality at 56 forces loss down to seven

Here work in history 56. The first three spaces give
$$
 V_3^\infty=\Pi_3+\langle X^5-rX^4\rangle
$$
by taking $Q/t$ and $L-(u/t)Q$. Write
$$
 W=X^4+tX^3+\alpha X^2+\beta X+\lambda,\qquad
 a=\alpha/t^2,\quad b=\beta/t^3,\quad c=\lambda/t^4,\quad
 \rho=u/t^2=O(1/|t|).
$$
The letters $a,b$ are scaled coefficients, not the earlier
product shifts in [LOW-PLANE-56](LOW-PLANE-56.md). The physical inequality there
and row 12 of (1) give
$$
 H'_8\le 2u-3t^2/4,\qquad H'_8=R_{12}+t^2-\alpha,
                \qquad a\ge 7/4-o(1).                             \tag{2}
$$
For $i\le7$ put $p_i=R_{14-i}/t^i$, $z_i=H'_{10-i}/t^i$.
Thus $p_0=1,p_1=0,p_i=O(|t|^{-i})$ for $i\ge2$. In the
auxiliary variable $y$ let $z_i,j_i$ be the coefficients
of the two series
$$
  \frac{\sum p_i y^i}{1+y+ay^2+by^3+cy^4},\qquad
  \frac{\sum p_i y^i}{(1+y+ay^2+by^3+cy^4)^2}.
$$
The first definition of $z_i$ agrees by (1). The second
gives $j_i=J_{6-i}/t^i$ through $i=3$.
Reducing by $\Pi_2$, $Q$ and $L$ to remove rows $3,5$ gives
$$
 \begin{aligned}
 H_{\rm red}&=X^{10}-tX^9+t^2z_2X^8+t^3z_3X^7+t^4z_4X^6
                               +t^6(z_4\kappa+\chi)X^4,\\
 J_{\rm red}&=X^6+t^2\kappa X^4,\\
 \kappa&=j_2-j_3+\rho j_1=7-8a+2b+3p_2-p_3-2\rho,\\
 \chi&=z_6-z_7+\rho z_5-z_4\kappa .
 \end{aligned}                                                     \tag{3}
$$
In particular $\chi$ is independent of $c$, since
$\partial_c z_i=-j_{i-4}$ for $i\ge4$ and $j_0=1$.
For $b=O(a)$ one has uniformly
$$
 \chi=3a^3-15a^2+18a-5+(a^2+4a-7)b+O(a^3/|t|).                    \tag{4}
$$
Set $c=0$ and expand the displayed series through seven.
Each monomial has at most three factors from $a,b$.
Replacing the $p_i$ by zero for $i\ge2$ and $\rho$ by zero
therefore incurs the indicated error even for unbounded $a$.

The scaled row $t^2 z_2=t^2(1-a+p_2)$ has magnitude comparable
to $a t^2$. Hence the fourth limiting pivot is at most eight.
If it were eight then
$$
 z_3=O(a/|t|),\quad z_4=O(a/t^2),\quad
                         z_4\kappa+\chi=O(a/t^4).
$$
But $z_3=2a-1-b-p_2+p_3$ forces
$b=2a-1+O(a/|t|)$ and $\kappa=O(a)$. Now
$$
       \chi=5a^3-8a^2+2+O(a^3/|t|)\ \gtrsim\ a^3
$$
by (2), a contradiction. This shows that the fourth pivot
is at most seven, including every unbounded rate of the
other input coefficients.

## 3. Losing the fourteen would already give complete low coverage

Unless all low triples are covered as in the introduction,
$V_4^\infty$ has highest pivot $d=6$ or $7$. Indeed its
dimension is six and it cannot then contain $X^4$.
In either case
$$
                  V_4+\langle J\rangle
                  \ \longrightarrow\ V_4^\infty+\langle X^4\rangle
                                                                    \tag{5}
$$
along the sequence. If $|t^2\kappa|\to\infty$ this follows
from the second row of (3). Otherwise pass to any subsequence
on which $t^2\kappa$ is bounded. Then $b=4a-7/2+O(1/|t|)$
and (4) gives
$$
 \chi=\tfrac12(a-1)(14a^2+9a-39)+O(a^3/|t|)\ \gtrsim\ a^3 .
$$
In $H_{\rm red}-t^4 z_4 J_{\rm red}$ the sixth row cancels
and the fourth row is exactly $t^6\chi$. It dominates all
the remaining rows since $z_3=O(a)$. Thus $X^4$ is again
in the limit, proving (5) by subsequences.

Now (1) places $V_5$ between $V_4$ and
$V_4+\langle J,R\rangle$, the latter tending to
$V_4^\infty+\langle X^4,R_\infty\rangle$ by (5) and the
fourteenth pivot of $R$. Consequently either all low triples
are covered, or
$$
 \begin{aligned}
    V_4^\infty&=\Pi_3+
       \langle X^5-rX^4,\ H_d\rangle,\quad
    H_6=X^6+\xi X^4\quad\text{or}\quad
    H_7=X^7+\eta X^6+\xi X^4,\\
    V_5^\infty&=V_4^\infty+\langle R_\infty+\zeta X^4\rangle .
 \end{aligned}                                                     \tag{6}
$$
Here $H_d$ denotes a reduced limiting polynomial. In particular
the fourteen stays centered and monic in every remaining case.

At general $h$ a remaining limit (6) must involve an additional
unbounded change **after the fifth space**. More precisely one
cannot have bounded normalized suffix parameters (1) of
TILT-WINDING-56 when written in convergent bases of $V_4,V_5$
with the fourteen monic and all lower constants removed.
For such parameters the limiting output comes directly from
these spaces by the same formulas. The possibilities for
$V_4^\infty$ have dimension at most three. A centered monic
fourteen modulo that space adds at most $13-6=7$ parameters.
The two product classes add at most twenty, the two terminal
operands at most sixteen and the final shifts modulo the
three lowest nontrivial readout slots at most two. In the
last step note that $V_3^\infty\subset\Pi_5$ does not
contribute to $h$. The resulting dimension bound
$3+7+20+16+2=48$ is strictly below 49. Thus these high
blocks lie in a proper algebraic exceptional set.
