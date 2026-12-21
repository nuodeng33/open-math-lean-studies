# Real compensation along readout lines of a reflected chart

Consider a reflection at which an ordered real pair is recovered by a
square root. One local branch of the inverse is lost on the negative
side. We give a criterion ensuring that a **different real branch**
compensates that loss along a nonempty open part of each general
readout line. It applies at any budget provided the stated chart and
rank tests hold.

In the six-product degree-32 problem all three reflection types of C
pass the criterion. For each type it applies to a fixed specified
direction, and also to a general direction in a five-dimensional
space, with the other parameters general. This controls finite portions
of the lines and gives no upper bound on the number of other solutions.
It does not prove joint density.

## 1. A general criterion

Use an n-dimensional real analytic chart
$\Phi(\theta)$ with n target coordinates. A distinguished source
coordinate t is constrained by $t>0$ for the indicated real lift.
We allow $\Phi$ to extend analytically across $t=0$.
Assume a smooth realization by actual programs on the positive side
of the source neighborhoods in use. No program at $t=0$ is assumed.
Choose a line $\theta(\rho)$ of the boundary $t=0$ along a
readout parameter. Suppose the full Jacobian is a pencil there:
$$
                  J(\rho)=d\Phi_{\theta(\rho)}=J_0+\rho A .
$$

**Readout rank bound.** Suppose ${\rm im}\,A\subseteq L$ and
$J_0(\ker A)\cap L$ has dimension at least b. Then
$$
                  \deg\det J(\rho)\le \dim L-b .                    \tag{1}
$$
Indeed choose b constant columns in L with linearly independent
values, after a constant basis change in the source. Every further
column selected from A lies in L. The determinant expansion gives
(1). In particular one can use any b *independent readout columns*
that can be reduced into L using other constant columns. If the
constant columns are dependent, the determinant vanishes identically.

Let $e_i$ denote one target coordinate direction and $e_t$ the
source coordinate direction. Put
$$
 \Delta=\det J,\quad u=\operatorname{adj}(J)e_i,\quad
 \nu=e_t^{\mathsf T}\operatorname{adj}(J),\quad U=u_t,\quad
 T=\tfrac12\nu\,d^2\Phi_{\theta(\rho)}[u,u].
$$
Assume that $\Delta$ has odd degree, and that $\Delta',U,T$
do not vanish at its real roots. A convenient sufficient condition
in polynomial charts is
$$
                     \gcd(\Delta,\Delta' U T)=1.                   \tag{2}
$$
These assumptions force at least one ordinary real fold on the line.
At **every** real root $\rho_*$ there is an open half-interval
ending at $\rho_*$, on the side
$$
                   -\Delta'(\rho_*) T(\rho_*) (\rho-\rho_*)>0,       \tag{3}
$$
with the following property. For each $\rho$ in that half-interval,
the boundary target $\Phi(\theta(\rho))$ has a second, regular
inverse in the positive source. Its whole target neighborhood is then
covered by positive lifts. In particular there is coverage across the
first local branch's negative side. Near the endpoint the second
parameter satisfies
$$
            t'=-\frac{\Delta'(\rho_*)U(\rho_*)^2}{T(\rho_*)}
                   (\rho-\rho_*)+O((\rho-\rho_*)^2).                \tag{4}
$$

**Proof.** The nonzero cofactor U permits the use of the n-1 other
target coordinates together with t as source coordinates near the
root. Denote these other targets by z, and write the remaining
output as $\varphi(z,t)$. The line of boundary targets has
coordinates $(z(\rho),\varphi(z(\rho),0))$. Along the line,
$\varphi_t=\Delta/U$, by the cofactor identity including its sign.
At $\rho_*$ the derivative of the inverse source coordinates in
the t direction is $u/U$. Contract the second derivative of
$\Phi$ along this curve with $\nu$. At the root $\nu J=0$
and $\nu_i=U$, hence $\varphi_{tt}=2T/U^3\ne0$.
This proves the fold claim. Divide
$\varphi(z(\rho),t)-\varphi(z(\rho),0)$ by t, extending at zero.
Its t derivative at the root is $T/U^3$, its $\rho$ derivative
is $\Delta'/U$. The implicit function theorem gives (4).
At the new root with $t'\ne0$, the derivative of the original
difference is $t'$ times the nonzero derivative of the divided
expression. The new inverse is therefore regular, proving (3).

**Different prefixes.** Suppose the chart also has a smooth label
$H(\theta)$, with
$$
                  K(\Phi(\theta),H(\theta))=t\,x(\theta)^2         \tag{5}
$$
for a smooth scalar K and nonvanishing x. Then the second boundary
inverse on the positive half-interval has a different label. The
two inverses stay separated on a small common target neighborhood.
Indeed their K values at the same target differ. More precisely
$dH[u]\ne0$ at the root, since differentiation of (5) on u
gives $K_H\,dH[u]=x^2 U\ne0$. This excludes an explanation just
by swapping the two inputs at the same prefix. If H is recovered
from a prefix space, those spaces are different too.

For a family of pencils with polynomial parameters, the odd-degree
hypothesis and (2) hold on a nonempty Zariski open set if the upper
bound (1) is odd, that degree is attained at a specialization and
the coprimalities hold there. For rational coefficients one can
use a good reduction modulo a prime, preserving the degree of
$\Delta$. To see this even if the degree of a test polynomial in
(2) falls, first invert the leading coefficient of $\Delta$.
The determinant of multiplication by the test polynomial in the
quotient by the monic cubic or other monic polynomial so obtained
is a rational function with nonzero specialization. This gives the
required coprimality at a general parameter. The same argument applies
to rational families on the indicated denominator opens when the
denominators are independent of the line coordinate.

## 2. A readout pattern at arbitrary scales

Let $d\ge4$, $E=\langle1,X,\ldots,X^{d-2},X^d\rangle$.
Use targets modulo E. Let D and M be monic of degrees $2d,3d$
respectively, with zero next-to-leading coefficients, depending on
the shape variables. Suppose that at the end of the program there
are independent affine readouts
$$
                              D V+\beta M,\qquad V\in E .
$$
Here D and M are independent of those readout variables. In particular
these columns need not be direct output weights in the raw program.
Suppose t is one of the other coordinates. Vary the readouts in
any direction $(v,\gamma)\in E\times\mathbb R$. The target
direction is $Dv+\gamma M$ and the variation of the Jacobian
has image in $L=\Pi_{3d-2}/E$, of dimension $2d-1$.
Indeed the degrees of the shape derivatives of D and M are at most
$2d-2,3d-2$, respectively. Of the readout columns, those on
$DX^j,\ 0\le j\le d-2$, already lie in L. The M column can be
reduced by subtracting $D[M/D]_+$ since its quotient has no
term of degree $d-1$. This gives d independent constant columns
in L unless the determinant vanishes identically. Consequently
$$
                            \deg_\rho\Delta\le d-1 .                 \tag{6}
$$
For even d this is an odd bound. The leading coefficient and
coprimalities must be checked in the actual family. A bound on
degrees alone does not force a real fold. The same dimension count
can be adjusted using (1) for other sets of independent readouts.

## 3. The three C reflections at degree 32

Use the three half-charts of [J44AE §5](../degree32/function-field-abc/J44AE/README.md)
and the common octic recovery in [the shared-prefix lemma](SHARED-PREFIX.md) §§1–5.
To avoid reliance on raw coordinate conventions, here is the full
map used in the check. Work modulo $E=\langle1,X,X^2,X^4\rangle$
at monic, centered degree 32, in the 27 target slots
$(3,5,\ldots,30)$ in that order. For $j\in\{1,2,4\}$ write
$$
\begin{aligned}
 D&=X^8+A X^6+B X^5+C X^4+\chi X^3+F X^2+G X+H_0,\\
 M&=X^{12}+\sum_{i\in\{10,9,8,6,5,4,3,2,1,0\}}m_iX^i+
                          (\chi+Am_9+Bm_{10}-2AB)X^7,\\
 V&=v_4X^4+v_2 X^2+\rho X+v_0,\\
 \Phi&=D(M^2-2ew-tw^2+K_j+\kappa D+V)+\beta M\bmod E.
\end{aligned}
$$
For $j=1,2$, take
$e=X^j,\ w=xD+yX^4+zX^{3-j},\ K_j=0$.
For $j=4$, replace the coordinate $\chi$ by $\tau$, put
$$
 \chi=AB/2+t\tau,\qquad e=X^4+(AX^2+BX)/2,\quad
 w=xD+yX^2+zX,\qquad K_4=\tau X^3 .
$$
In all cases t is allowed either sign for the polynomial calculation.
For $t>0$ the half-difference is $e/\sqrt t+\sqrt t\,w$.
As $e^2/t+K_j$ belongs to $\langle D,E\rangle$, absorb this
term and use the actual C product pair and readout. The first three products
are obtained from the [real octic formula](SPACE-DESCENT.md#3-six-and-seven-products)
and the fourth is $HL$ with the normalization in SHARED-PREFIX §5. Restoring the four discarded
coefficients is free.

Use the following nonzero guards, independent of the readouts:
$x,h,\sigma\ne0$, with h and $\sigma$ as in SHARED-PREFIX.
For clarity, $L=X^4+(m_{10}-A)X^2+(m_9-B)X$,
$h=\mathrm{res}(D/L)$. The constant-free H with
$H-D\in E,\ HL-M\in\langle D,E\rangle$ is unique by (1)
of that note, using equality of the dimensions. Then
$W=(D-H)-D(0)$ and $\sigma=\mathrm{res}(W L^2/H)$.
As explained there these conditions hold at general points on
each reflection, including $j=4$. They hold for every readout
on such a line. From (6) of that note, the scalar $K(Y,H)$
there satisfies (5) with the present x. This identity on the
positive side extends analytically through zero. The $K_j$ in
the displayed chart is a separate additive correction term.

**Result.** Fix j. At a general real choice of the 25 boundary
parameters other than $\rho$, the entire real $\rho$-line
has at least one and at most three of the folds of §1. All
zeros of the determinant on that line are simple ordinary folds.
Each of them gives the open interval of real compensation (3) and
the distinct H in (5). The same holds for a general nonzero direction
in the five variables $(v_4,v_2,\rho,v_0,\beta)$ and a general
base point of the line. Here 'general' deletes proper algebraic
subsets in parameter space. The proof gives neither such a statement
for every direction nor an assertion that every boundary target is
covered by a second solution.

For the specified $\rho$-line the target increment is $DX$;
hence **all target coefficients of degrees 10 and higher are fixed**.
In the general five-variable version the increment has degree at most
12. On an interval of compensation both sides of the first limiting
branch are in the actual real image of C at the same budget. This
uses no assumption of regularity of any other chart at the same target.

### Exact check of simplicity and the fold condition

[Verification script](c_reflect_fold.py) and [actual run](reflection-replay.txt).

```sh
python -B c_reflect_fold.py
```

using standard Python. The ordered 27 source parameters are
$$
 (A,B,C,\chi,F,G,H_0,\ m_{10},m_9,m_8,m_6,m_5,m_4,m_3,m_2,m_1,m_0,\
                 x,y,z,t,\kappa,v_4,v_2,\rho,v_0,\beta)
$$
with the stated substitution for $\chi$ at $j=4$.
Take $e_i$ in §1 to be the coordinate direction of $Y_3$.
Keep $\rho$ as a variable. The other parameters are the common
small integer sample from J44AE, namely the entries in
$$
 (2,-2,3,10,1,-2,1,\ 1,3,2,-3,2,1,2,4,-3,2,\
                        2,3,-5,0,\ 4,3,-1,\rho,2,5).
$$
The following coefficient lists are in ascending powers of $\rho$
modulo 101. Trailing zeros are omitted.

| j | $\Delta$ | U | T |
|---|---|---|---|
| 1 | 18,34,39,66 | 34,23,98 | 83,64,25,17,58,44,71,13 |
| 2 | 45,34,33,1 | 48,63,59 | 45,36,34,79,67,5,51,59 |
| 4 | 65,82,91,87 | 73,73,44 | 47,64,66,54,84,8,87,14 |

For each row the script divides polynomials over the prime field and
checks that the three gcds of $\Delta$ with $\Delta',U,T$
are all one. By (6) the determinant has degree at most three, and
the indicated leading terms show equality. This one direction is
also a witness for the nonvanishings with a general direction.

For the degree bounds in the computation, the full chart has degree
at most nine in all its source parameters. Thus interpolation at ten
points computes its first variations and the coefficient of order
two in an arbitrary direction exactly. The Jacobian is affine in
$\rho$, and only the four rows $3,5,6,7$ can depend on
$\rho$ for this direction, by the form of $X\,\delta D$.
Hence each adjugate entry has degree at most four and T has degree
at most $4+2\cdot4+1=13$. The script uses fourteen distinct
values with nonzero determinant, forming adjugates by determinant
times inverse. No conclusion is inferred from a numerically small
singular value.
