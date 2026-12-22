# Every degree-56 target has a regular real weak extension of history 39

In the centered monic space there are two global real analytic
semialgebraic sections of the weak problem, with opposite signs
of the prefix residue. Each lies in a two-parameter family at every
target. Both the seventh readout and the actual quotient are regular
in the lower weak chart at fixed quartic parameters. The result uses
one real nonsingular point over the monomial.

## 1. The precise relaxation

Put $E=\langle1,X,X^2,X^4\rangle$ and
$$
 \begin{split}
 L&=X^4+dX^2+eX,\qquad
 H=X^8+H_6X^6+H_5X^5+H_4X^4+H_3X^3+H_2X^2+H_1X,\\
 T&=HL,\qquad V=\langle T,H,E\rangle,\qquad
 h=H_3-H_6e-H_5d+2de\ne0 .
 \end{split}
$$
The first four products are genuine by [CUBIC-LINE §1](CUBIC-LINE.md).
Allow the next two registers to be **any** monic $F,G$ in the
product span $V^2$, of degrees 24 and 20. By
[PENCIL-44 §1](PENCIL-44.md) these are exactly
$$
 \begin{split}
 F&=H^2(L^2+aL+b)+HA+B,\\
 G&=H^2(L+c)+HC+J,\qquad A,B,C,J\in\Pi_6.
 \end{split}                                                       \tag{1}
$$
With $W=V+\langle F,G\rangle$ use the usual two final products
$$
 \begin{split}
 Y&=FG+w,\quad w\in V,\qquad D\in T+\langle H,E\rangle,\\
 N&=DY+\alpha F+\beta G+q,\qquad q\in\langle H,E\rangle .          \tag{2}
 \end{split}
$$
This is a relaxation only at the two middle products. In particular
all coefficients of $N$, including the entire remainder, are used.
Write $\pi_D,\rho_D$ for ordinary quotient and remainder. Since
$\pi_D(V^2)\subset V$ by [COMMON-FIBER §2](COMMON-FIBER.md),
$$
   \pi_D N=FG+w+\pi_D(\alpha F+\beta G),\qquad
                      \rho_D N\in\rho_D W.                         \tag{3}
$$
Thus both lower weak outputs use the same $V,F,G$.

## 2. Exact global sections

**Theorem.** For every real centered monic $N$ of degree 56 and
either sign, take any sufficiently small nonzero real $s$ of that
sign. More explicitly it suffices that
$$
       |s|\le1,\qquad
        |s|^{56-j}|N_j|\le2^{-86}\quad(0\le j\le54).
$$
Prescribe $d,e$ independently in the rectangle
$$
       |s^2d-31/50|\le2^{-90},\qquad
       |s^3e-49/100|\le2^{-90}.                                   \tag{4}
$$
There is an exact real solution of (1)–(2) with
$\operatorname{sgn}h=\operatorname{sgn}s$.
At fixed $d,e$ the map of its 55 remaining parameters to the
55 variable target coefficients is regular. The two 43-variable
weak maps for the outputs in (3) and (2) are regular as well.
The seven residue columns $F,G,H,X^4,X^2,X,1$ modulo $D$
are independent, already on rows $11,10,8,4,2,1,0$.

Indeed §3 solves the normalized problem with independent
quartic parameters $s^2d,s^3e$ and target $s^{56}N(X/s)$.
Undo the dilation by sending each monic degree-$m$ register $P$
to $s^{-m}P(sX)$, with its corresponding rescaling of readouts.
These are invertible changes in both parameter and target
coordinates. They commute with division with the corresponding
weights, preserve the residue minor up to nonzero factors, and
the prefix residue has weight five. The inverse in §3 is unique
in the specified box and analytic by the implicit function
theorem. Its graph is semialgebraic by its polynomial equations
and box constraints.

To obtain global sections without a choice depending on an
unknown solution use
$$
       s=\pm 2^{-44}\left(1+\sum_{j=0}^{54}N_j^2\right)^{-1/4}
$$
and take the centers in (4). The inequalities hold strictly.
The two free parameters in (4) change the actual divisors
independently, because direct multiplication of the leading rows
gives
$$
                 D_{10}=(N_{54}+d)/5,\qquad
                 D_9=(N_{53}+e)/5 .
$$
Input translation and output scaling restore arbitrary
degree-56 targets. There is no approximation step in this weak
coverage. The assertion does not supply either of the two real
product classes needed to generate $W$ over $V$ in a true program.

## 3. A 55-column interval check

Run [weak_sixth_56.py](weak_sixth_56.py) with Python,
python-flint and assertions enabled. At fixed $d,e$ use parameters
$z_0,\ldots,z_{54}$ in this order:

| Indices | Entries |
|---|---|
| 0–5 | $H_6,H_5,H_4,H_3,H_2,H_1$ |
| 6–7 | $a,b$ |
| 8–21 | $A,B$ each in descending degree |
| 22 | $c$ |
| 23–36 | $C,J$ each in descending degree |
| 37–42 | $w$ on $T,H,X^4,X^2,X,1$ |
| 43–47 | $D-T$ on $H,X^4,X^2,X,1$ |
| 48–49 | $\alpha,\beta$ |
| 50–54 | $q$ on $H,X^4,X^2,X,1$ |

The output $\Phi$ consists of rows 0 through 54 of $N$. For
example if $P=DG+\alpha,\ Q=DF+\beta$, the multiplier on
$\delta H$ in $d\Phi$ is
$$
 P\big(2H(L^2+aL+b)+A\big)+Q\big(2H(L+c)+C\big)
       +D(z_{37}L+z_{38})+Y(L+z_{43})+z_{50}.
$$
The other columns are direct linear multipliers in (1)–(2).

Use the given integer seed in units $10^{-14}$, five Newton
proposals at $d=31/50,e=49/100$ and 256-bit ball arithmetic.
Let $x$ be the dyadic midpoint and $B_0$ the midpoint of
the inverse differential there. In the maximum norm, on the
entire box about $x$ of radius $2^{-60}$, with both quartic
parameters varying as in (4) at $s=1$, the checks give
$$
 \|B_0\|<2^{19},\quad \|I-B_0 D_z\Phi\|<1/4,\quad
 \|B_0\Phi(x,d,e)\|<2^{-64},\quad h>1.5 .
$$
Consequently the preconditioned iteration for every target in
the stated box is a strict contraction into the parameter box,
since $2^{-64}+2^{19}2^{-86}+2^{-62}<2^{-60}$. This proves
existence and regularity simultaneously, including at $X^{56}$.

The remaining tests use the same entire box. The absolute
residue minor exceeds $0.01$. The lower Jacobian in the first
43 variables at $Y$ uses the multiplier
$G(2H(L^2+aL+b)+A)+F(2H(L+c)+C)+z_{37}L+z_{38}$
on $\delta H$. To check the corrected lower point, write
$R=\pi_D(\alpha F+\beta G)\in V$. In the lower chart its
entries are added to the free readout coefficients. Thus the
only change to the lower differential is the additional
multiplier $R_{12}L+(R_8-R_{12}T_8)$ on $\delta H$. This is
the independent lower readout chart at the new point, with
no derivative of the correction rule itself. Each lower
matrix satisfies the same inverse-defect bound with its own
midpoint preconditioner. See [the replay](weak-sixth-56-replay.txt).
