# Actual separation for every target and every five-row prescription

Use [RESIDUE-FIVE](RESIDUE-FIVE.md) §§1–5 and its two large-divisor solutions. Write
$\varepsilon=1/s$, $g=c_*-a$, $j_*=c_*k-m$, $l=(V_1,U)$
and $z=m-i$. Row subscripts of polynomials refer to ordinary
exponents. The second shift of the first mark is
$B=\tau_{\rm act} H+b_L L+i'\cdot X$.
The scale of the divisor in RESIDUE-FIVE has
already been fixed at a sufficiently large finite value.

**Claim.** For every real centered monic $N$ of degree 56,
prescribe arbitrarily the five quotient errors at
$17,16,15,14,13$. There are two distinct true marks and a
true seven-product output on that same space with these errors,
entire remainder exact and all other quotient errors supported
at $11,10,9,7,6,5,3$. This holds for either sign of $R_{11}/h$
in RESIDUE-FIVE and for every sufficiently large $|s|$ of
either sign. One may also prescribe any fixed nonzero real value
of $s\ell$, where $\ell$ is the difference of positions.
For all five prescriptions zero this proves the seven-entry result with actual finite products at **every** target. It gives
no conclusion at zero error in the other seven rows.

The main identity along the complete implicit branch is
$$
           \partial_{b_L}\partial_\varepsilon(c-a)(0,b_L)=2.
                                                               \tag{1}
$$
Here $b_L$ is temporarily a free control. At $\varepsilon=0$
the solution has
$$
 c=c_*=a=g=0,\quad r=1,\quad z=i=m/2,\quad
 l\cdot m=0,\quad j_*=-m,\quad z_5=-x_3,\quad y_3=0.
                                                               \tag{2}
$$
All unknowns on this locus can be held fixed as $b_L$
varies except $\omega$. Indeed in the last readout solve
only $b_L+\omega$ occurs. All equations differentiated
below are independent of $\omega$. The determinant guards
include $x_3\ne0$, $l\cdot k=2UV_1\ne0$.

## 1. The five equations and direct variations

Let $E_j$ denote row $j$ of $Z-F'G'$. Use vector notation
$\mathbf M_{23}=(M_2,M_3)$ and
$\mathbf W=(M_6,M_7)+(d,e)M_4$. The exact relations are
$$
 \begin{aligned}
 E_{17}&=M_3,\quad E_{15}=M_5+C_{18} M_3,\\
 (E_{14},E_{13})&=\mathbf W+2(u,v) E_{16}
                         +(C_{17}M_3,C_{18}M_5+C_{16}M_3).
 \end{aligned}                                                   \tag{3}
$$
This follows by retaining $M_3,M_5,E_{16}$ in the coefficient
multiplication of RESIDUE-FIVE §1. The entries $C_{16},C_{17},C_{18}$
are bounded and analytic through the reciprocal scale zero.
Thus bounded prescriptions only change the five scaled equations
by terms of order at least five in $\varepsilon$, leaving
the limiting implicit solve and its first derivative unchanged.

A dot in §§1–3 denotes the **explicit** derivative in $b_L$,
with $N,D$ and the other shape coordinates, including the
actual octic coefficient of $B$, held fixed. The changes of
the solved variables will be included only in §4.
The quadratic root $b$ is independent of $b_L$ by
[RESIDUE-PAIR](RESIDUE-PAIR.md) (13). Hence
$$
       \dot P=(D+sA)L,\qquad
       \dot C=-\dot P/J,\qquad
       \dot J=\dot P/C-P\dot C/C^2 .
$$
Use the cap convention of [RESIDUE-THREE](RESIDUE-THREE.md) §2 and
$F=A/D,\ M=(1-sF)^{-1}$. With $C=DA$ modulo cap 16 and
$J=D/A-s$ modulo cap zero these give
$$
 \dot C=-AL(1+sF)M\pmod{\text{cap }8},\qquad
 \dot J=2(L/A)(1+sF)M\pmod{\text{cap }-8}.                       \tag{4}
$$
Indeed $\dot P$ has cap 16. In the last formula combine
$1+(1+sF)M=2M$. At every fixed Laurent row the finite
coefficient extractions are valid by the recursions of that note.


## 2. The divided square rows

Use the first two of the last three square coordinates in
RESIDUE-FIVE (5), with the residual taken as left minus right.
Write the divided residual as
$$
             i-ck-rz+\varepsilon p+O(\varepsilon^2).
$$
We have
$$
                              \dot p=k .                           \tag{5}
$$
For details, the cross coefficients of $G$ do not depend on
$b_L$. In fact $\dot C$ has degree at most twelve with no
eleventh row, so cannot affect the cross terms. Also the
$s^1$ part of $\dot C$ in (4) is $-2A^2 L/D$ up to
cap four in $X$, which is old after taking the polynomial
part, since $A^2L/D$ has the head of $H$. Its $s^2$
and higher parts likewise vanish modulo $V$ by their caps.
Thus $\dot\gamma/s^2=O(\varepsilon^2)$.
The three high square coordinates do not use the quartic
coefficient, and give no explicit first-order $b_L$
variation in $A'_H,A'_{X^2},A'_X$.

The lower pair of components of a square with quartic coefficient
$v$ and two-vector $j$ is $2vj-v^2k$.
In (5) of RESIDUE-FIVE the left quartic has explicit derivative
$-\varepsilon$, the right square $+\varepsilon$, and the
additional $4\operatorname{coord}(AB)/s$ in the residual
contributes $4\varepsilon(i-ak)$ to this pair.
Consequently its coefficient of $\varepsilon$ after direct
differentiation is
$$
       -2(i-(2c-a)k)-2(i-ak)+4(i-ak)=4(c-a)k .
$$
Analytic divisibility by $4(c-a)$ gives (5), also at equality.

## 3. The next two negative rows

For a Laurent series $P_0$ write
$$
    B(P_0)=((P_0)_{-2},(P_0)_{-3}),\qquad
    C_0(P_0)=((P_0)_{-6},(P_0)_{-7})+(d,e)(P_0)_{-4}.
$$
No use of the marked operand $B$ as a variable is intended
in these two operators. We list the explicit derivative identities
from (4).
$$
 \begin{array}{lll}
   [s^1]B(\dot J S)=0,&
   [s^2]C_0(\dot J S)=0,& [s^0]C_0(\dot J)=-2k,\\
   [s^4]B(\dot{(JC_-)})=0,&
   [s^5]C_0(\dot{(JC_-)})=0,& B(\dot J)=0.
 \end{array}                                                      \tag{6}
$$
Here $[s^a]$ denotes the indicated coefficient in the expansion
at infinity. For the first row the three needed series are
$4LS/D,\ 4LSA/D^2,\ 2L/A$. The first is one times four
up to cap $-4$, the second has leading degree $-4$ with
second and third drops $-d,-e$, and the third has leading
degree $-4$ with drops $d-u,e-v$. This proves that row.
The final identity follows from the exact expression for
$J_{-2},J_{-3}$ in RESIDUE-THREE. To check the two remaining
identities, use $J\dot C=-\dot P$,
a polynomial, so at negative Laurent coefficients
$$
                 \dot{(JC_-)}=\dot J C_- - J_-[\dot C]_+ .
$$
The two terms on the right have cap at most twelve, since
$C_-$ has cap at most sixteen, $J_-$ cap at most zero
and $\dot C$ cap at most twelve. Neither pair of requested
powers can occur.

Now use $\Delta=xS+y\psi+z_0+C_-$ with the ordinary
solves of RESIDUE-THREE (6). The leading terms
$x_3,y_3,z_5$ are independent of the direct variation.
The dot derivatives of $x,y,z_0$ thus have orders at most
$s^2,s^2,s^4$. When paired with $l$, their contributions
to the first subleading terms of $\mathbf M_{23}$ and
$\mathbf W$ vanish at (2). Indeed
$$
  [s^2]B(JS)=-2z,\quad B(J)=j_*,\quad
  [s^3]C_0(JS)=-2z,\quad [s]C_0(J)=-2(z-gk)
$$
are all orthogonal to $l$ there, while the $\psi$ terms
are lower by another order. Terms with $\dot J\psi$ also
give zero at the required orders, by (4). It follows by (6)
that at (2) the direct derivatives of the first subleading
coefficients satisfy
$$
      l\cdot[s^4]\dot{\mathbf M}_{23}=0,\qquad
      l\cdot[s^5]\dot{\mathbf W}
                       =-2z_5 l\cdot k=2x_3 l\cdot k .            \tag{7}
$$


## 4. Derivatives along the implicit solution

For any solved variable $v$ write $v^\sharp$ for
$\partial_{b_L}\partial_\varepsilon v$ at $\varepsilon=0$.
The leading equations do not involve the free $b_L,\omega$
in the square and quotient rows, and all other limiting
variables are independent of $b_L$. Thus for these rows the
mixed derivative is their ordinary limiting differential on
the sharp vector plus the direct first-order derivative just
computed. The $k$ and $l$ vectors can vary along the
solution. The following calculation uses their values at the
limiting point. In the relevant differentials they are multiplied
by $c,c_*$ or $g$, which vanish at the limit.

First use (5) in the divided square equation. With
$z=m-i$ and $r=1$ at the point, this gives
$$
           2z^\sharp=m^\sharp-c^\sharp k-r^\sharp z+k.
$$
Next $M_2$ vanishes identically and $M_3$ equals the
prescribed bounded seventeenth error. The leading pair in
$\mathbf M_{23}/s^5$ is
$-2x_3z+z_5(c_*k-m)$. Differentiate, pair with $l$,
and use the first formula of (7). As $z_5=-x_3$ and
$l\cdot z=l\cdot m=0$, this gives
$$
     0=-x_3 l\cdot(2z^\sharp+c_*^\sharp k-m^\sharp)
       =x_3(l\cdot k)(c^\sharp-c_*^\sharp-1).
$$
Hence $c^\sharp-c_*^\sharp=1$.

The leading pair in $\mathbf W/s^6$ is
$-2(x_3+z_5)z+2z_5gk$. By (3) the scaled right sides have
zero first derivative. Applying the second formula of (7)
gives
$$
                0=-2x_3(l\cdot k)g^\sharp+2x_3(l\cdot k).
$$
Therefore $g^\sharp=1$. Adding proves (1).

## 5. Choosing a true position before taking the large scale

At $\varepsilon=0$ one has $c-a=0$ identically as a
function of the free $b_L$. Accordingly $s\ell=-r(c-a)/
\varepsilon$ extends analytically, with value
$C-2b_L$ at zero, for some real constant $C$ independent
of $b_L$. This identity holds for all finite values of the
free control. The limiting data of RESIDUE-FIVE use only
$b_L+\omega$ and the same nonzero pivots at every such
value. Equivalently the first correction in the implicit
solve is a unique linear solve depending analytically on
$b_L$ throughout the real line. Its derivative in (1) is
constant there.

For any prescribed nonzero $\Lambda$, fix the unique
limiting $b_L$ giving $C-2b_L=\Lambda$. The implicit
function theorem with derivative $-2$ gives $s\ell=\Lambda$
**exactly** for sufficiently small nonzero reciprocal scale,
with either sign. In particular $\ell\ne0$ at every such
solution, giving the two genuine products. The five quotient
error entries can be prescribed independently as asserted.
All arguments allow arbitrary compact sets of the target,
these five entries and $\Lambda\ne0$, with a uniform
threshold by finitely many neighborhoods, separately for
the two residue signs. No claim is made that the two programs
use a common divisor.

The open-image and rank conclusions for the seven-dimensional
correction from RESIDUE-FIVE still concern general targets.
The present stronger assertion concerns the existence of true
distinct positions and the five simultaneous prescriptions.

The [mixed derivative tests](residue_separation.py) run the [weighted identities](residue_five.py) and then verify the explicit derivative entries, polynomial division at the two equal positions and both scalar pivots. See the [joint replay](residue-finite-replay.txt).
