# A seven-equation degree and an eight-equation degree jump at 44

Use the ordinary centered monic degree-44 chart in [HIGH-PAIR-44](HIGH-PAIR-44.md) §6
and [LOG-ACTION](LOG-ACTION.md). Write $\operatorname{res}=[X^{-1}]$ at infinity.
The discussion is for real coefficients unless explicitly complexified.

**Result.** Fix arbitrary entries $Y_{42},\ldots,Y_{31}$ of the monic
centered target $Y$. The quartic $L=X^4+dX^2+eX$ may be any one
satisfying the usual nonzero prefix residue. Choose arbitrary general
head coordinates $a_0,r,A,B$ as specified in §1. Either sign of the
minimum $\delta$ of the first square quadratic is allowed. Then there
are nonempty open sets of three further real coefficients in the
degree-twenty divisor such that, **for every choice of all the remaining
target entries**, the following eight equations have a real solution:
$$
     \operatorname{res}(F/H)=0,\qquad
               [X^i]\,(Y-FG)=0\quad(13\le i\le19),                   \tag{1}
$$
where $F=[Y/G]_+$. The solutions supplied here have $F,G\in V^2$.
The conclusion also holds for arbitrary constant changes of the eight
equations when the seven remainder equations are written in their
logarithmic gradient coordinates below.

More precisely, there are two nearby open sets of the additional
three coefficients on which the eight-variable maps are proper of
complex degree **20** and their real oriented degrees differ by two
in absolute value. On at least one set the degree is nonzero and
has magnitude at least two. In particular regular values on this
set have at least two real preimages. Section 8 gives the exact reduced degree on either side and on the wall.
A simpler seven-variable map
has a nonzero degree with one more coefficient fixed, without
imposing the first equation of (1).

These are global statements on actual coefficient rows of the weak
factor problem. Equation (1) still leaves seven conditions on
$Y-FG$ below degree thirteen and both real product markings.
No assertion about a complete seven-gate inverse follows without
those additional conditions.

## 1. Coordinates and the available freedom

Put
$$
 H=X^8+uX^6+vX^5+b_4X^4+wX^3+b_2X^2+b_1X,\qquad
 h_0=\operatorname{res}(H/L)=w-ue-vd+2de\ne0,
$$
$$
 E=\langle1,X,X^2,X^4\rangle,\quad T=HL,\quad V=E+\langle H,T\rangle.
$$
The three high equations fix $u,v,w$ so that the logarithmic drops
$2,3,5$ of $Y$ agree with those of $H^4L^3$. At every upper target
one can choose such an $L$ with $h_0\ne0$. By HIGH-PAIR-44 (17)–(20)
the four head entries $a_0,r,A,B$ can be chosen freely, determining
$b_4,b_2,b_1,c_G$. Write $\Theta=AX^2+BX$. Define
$$
 \begin{aligned}
 G_0&=H^2(L+c_G)-HL\Theta-rh_0 HX^3+H(k_4 X^4+k_2 X^2+k_1X),\\
 G&=G_0+sH+U,\qquad U=\sum_{i=0}^6 t_i X^i,\qquad x=t_6,\ y=t_5,\ z=t_3,\\
 J&=Y/G_0^2,\qquad W=Y/G_0^3,\qquad q_i=\operatorname{res}(J X^i).
 \end{aligned}                                                      \tag{2}
$$
The coefficient $k_4$ here is a free shift, distinct from a Laurent
entry called $k_4$ in HIGH-PAIR-44. All these $G$ are in $V^2$.
The upper equations for $F=[Y/G]_+$ in $V^2$ are already satisfied.
The remaining condition for $F\in V^2$ is the first equation of (1),
since $V^2=\Pi_6+H\Pi_6+H^2\langle1,L,L^2\rangle$.

In particular
$$
 \begin{gathered}
 J=L+c+O(X^{-2}),\qquad q_0=0,\quad q_1=A,\quad q_2=B,\quad q_4=C,\\
 C=h_0r-(u-d)B-(v-e)A,\qquad
 \rho=C+dB+eA,\qquad \zeta=c-c_G=a_0-2r .
 \end{gathered}
$$
Define $D_i=\operatorname{res}(JH X^i)$,
$U_i=\operatorname{res}(WH X^i)$ and
$V_i=\operatorname{res}(WH^2 X^i)$, where $U_i$ here denotes
a Laurent entry, not a coefficient of $U$. The required fixed entries
follow from
$$
       WH^2=J/(G_0/H^2)=1+\zeta X^{-4}
           +(2A-d\zeta)X^{-6}+(2B-e\zeta)X^{-7}+O(X^{-8}).
$$
Indeed $G_0/H^2=L+c_G-AX^{-2}-BX^{-3}+O(X^{-4})$. This gives
$$
 \begin{array}{c|rrrrrr}
 i&7&8&9&10&11&12\\ \hline
 U_i&1&0&-u&-v&\zeta+u^2-b_4&2uv-w
 \end{array}
$$
with all smaller $U_i=0$, and
$V_0=V_1=V_2=V_4=0$, $V_3=\zeta$, $V_5=2A-d\zeta$, $V_6=2B-e\zeta$.
Also $\operatorname{res}(WX^i)$ vanishes for $i<15$ and has values
$1,0,-2u,-2v$ for $i=15,16,17,18$.

The shifts $(k_4,k_2,k_1)$ may equivalently be chosen as
$(q_3,q_5,q_6)$. The change is affine triangular with diagonal $-2$,
by $\partial_{k_j}q_i=-2U_{i+j}$. Moreover $D_0$ is constant under
these changes by the vanishing of $V_4,V_2,V_1$. Thus
$$
 D_0=q_8+u q_6+v q_5+b_4 C+w q_3+b_2 B+b_1 A,\qquad
 \partial_{q_6}q_7=0,\qquad \partial_{q_6}q_8=-u                   \tag{3}
$$
at fixed $q_3,q_5$. The last two also follow from $U_8=0,U_9=-u$.

We use only the following head assumptions:
$$
                A B \rho \ne 0,\qquad
                   4AB+h_0r\zeta-2D_0\ne0.                        \tag{4}
$$
They are general even for fixed upper data and $L$. In fact
$j=\operatorname{res}(J(H+r\psi-\Theta))=D_0+h_0r^2-2AB$,
where $\psi=X^4+(u-d)X^2+(v-e)X$. The last expression in (4) is
$h_0 r a_0-2j$. By HIGH-PAIR-44 (19),
$$
      j=-h_0\delta/4
       =h_0(\xi+a_0^2/3-3r^2/8)+3AB/4
$$
with $\xi$ fixed. This proves the assertion on generality and permits
either strict sign of $\delta$.

## 2. An exact cubic potential

The seven high remainder equations are equivalently the vanishing of
the seven derivatives with respect to $t_i$ of
$\operatorname{res}(Y\log(G/X^{20}))$. Indeed the derivatives are
$\operatorname{res}(YX^i/G)$, and their relation to the ordered
remainder rows $19,18,\ldots,13$ is triangular with unit diagonal.
With $D=sH+U$ the potential, up to a constant, is exactly
$$
       \operatorname{res}\left((Y/G_0)D-JD^2/2+WD^3/3\right).       \tag{5}
$$
All later terms have degree below $-1$. The first equation of (1) is
$$
       z=(v-e)x+(u-d)y+\gamma,\qquad
                    \gamma=\operatorname{res}(Y/(G_0H)).          \tag{6}
$$
Indeed the change is $-\operatorname{res}(JD/H)$, since the quadratic
change after division by $H$ is of order zero with missing next term.
Here $\operatorname{res}J=0$, and $J/H$ starts with
$X^{-4}+(d-u)X^{-6}+(e-v)X^{-7}$.

We keep $s$ as an independent variable, differentiate (5) at fixed
$s$ and only then apply (6). Write
$\ell_i=\operatorname{res}(YX^i/G_0)$, and $C_i$ for the seven
derivatives. Their complete formula is
$$
 C_i=\ell_i-sD_i-\sum_jq_{i+j}t_j+s^2V_i
             +2s\sum_jU_{i+j}t_j
             +\sum_{j,l}\operatorname{res}(WX^{i+j+l})t_jt_l .
                                                                    \tag{7}
$$
Here and below the seven entries $\ell_i$ and $\gamma$ may absorb
arbitrary real constant shifts. The nonlinear and linear coefficients
in (7) need not all be fixed by the upper data through row 31.
Only the specific coefficients used at the projective boundary
need that property.

## 3. A simpler seven-row degree

Freeze $s$ and use the moving origin $G_0+sH$ for this section,
recomputing $J,W,q_i,\ell_i$ there. Write $P_j=(q_{a+b})_{0\le a,b<j}$.
Choose $q_3$ with
$$
             \det P_3=-A^2 C+2ABq_3-B^3\ne0.
$$
By varying $q_6$, $\det P_4$ can be made nonzero since its slope is
$\det P_3$. Under variation of $s$, $q_7$ has slope $-2$ and $q_8$
is constant, while $q_i$ for $i\le6$ are unchanged. Thus
$\det P_5\sim-q_7^2\det P_3$ for large $|s|$. For these choices, (5)
is a quadratic in $t_0,\ldots,t_4$ with constant Hessian $-P_5$
and cubic part in all seven variables
$$
                   x^2 t_3+2xy t_4+y^3/3-2u x^2y-2v x^3/3 .
$$
Eliminating the first five derivatives leaves the gradient in $x,y$
of a polynomial $\Psi$ of degree four. Its top two parts have the
form
$$
        \Psi_4=\tfrac12x^2(a x^2+4bxy+4c_*y^2),\qquad
                    \Psi_3(0,y)=y^3/3 ,
$$
where $\begin{pmatrix}a&b\\b&c_*\end{pmatrix}$ is the last
two-coordinate block of $P_5^{-1}$. Its determinant is
$\det P_3/\det P_5<0$ and $c_*=\det P_4/\det P_5\ne0$.

The planar gradient is proper of degree $-2$. Here is a direct
verification. Its leading gradient on the circle can vanish only
at the two vertical points, since the other two linear factors
of $\Psi_4$ are simple and nonvertical. If a sequence with
$|y|\to\infty$, $x=o(|y|)$ has bounded gradient, its first component
has the form
$4c_*xy^2+O(x^2|y|+|x|^3+y^2)$, forcing $x=O(1)$. The second
component then equals $y^2+O(|y|+1)$, impossible. These estimates
are uniform on compact sets of coefficients with the indicated guards.
Thus deform the quadratic factor to one with no cross term and
opposite diagonal signs, by varying $b$ while keeping $c_*$ and the
negative determinant fixed, then varying the magnitudes. Drop all
lower terms except $y^3/3$. Up to reversing the sign of the whole
potential and reflecting $y$ one obtains
$$
                    \Psi=x^4/4-x^2 y^2/2+y^3/3 .
$$
For the regular gradient value $(0,1)$ its equations give $x=0$,
$y=\pm1$, or $x=\pm y$, $y^2-y^3=1$. The latter equation has
one negative real root and no positive root. The two Jacobian
signs at $x=0$ are opposite. At the two remaining points the
determinant is $2y^2(2y-3y^2)<0$. Thus the planar degree is $-2$.
Reflection in the variables of a potential conjugates its gradient
and reversing both output signs preserves degree, so the calculation
works for either sign of $c_*$. The full seven-equation degree
is nonzero, up to a fixed orientation sign for the eliminated block.
All constant changes of the seven equations are allowed.

## 4. Eliminating four coordinates in the eight-row problem

Return to (2) with the original $G_0$ and let $s$ vary. Write
$$
   I=(0,1,2,4),\qquad p=(t_0,t_1,t_2,t_4)^t,\qquad
      Q=(q_{i+j})_{i,j\in I},\qquad P=P_3 .
$$
Here $t$ as a separate letter will be the projective homogenizing
coordinate, and the superscript $t$ denotes transpose. Assume
$\det P\det Q\ne0$. For every $q_3$ with $\det P\ne0$ and every
$q_5$, all sufficiently large $|q_6|$ work, since by (3)
$\det Q$ has leading term $A^2 q_6^2$.

Put $\mathbf q_i=(q_{i+j})_{j\in I}$ as a column, and similarly use
$D_I,\ell_I$. The four equations $C_I=0$ and the first equation of
(1) determine $z,p$ uniquely. Their formulas after homogenization to
degrees one for $z$ and two for $p$ on $[x:y:s:t]$ are
$$
 \begin{aligned}
 z &= (v-e)x+(u-d)y+\gamma t,\\
 Qp &=2(0,sx,sy,xy+s(z-u y-v x))^t\\
    &\hspace{8mm}-t(sD_I+z\mathbf q_3+y\mathbf q_5+x\mathbf q_6)
                                     +t^2\ell_I.                   \tag{8}
 \end{aligned}
$$
Indeed the submatrix of the gradient in the four $p$ coordinates is
constant $-Q$, because no cubic in (5) can contain two such entries.
In particular the apparent term $st_4^2$ has coefficient $U_8=0$.

After this substitution the three remaining equations are cubics.
For their homogeneous forms denote by $\mathcal C_i$ the expressions
$$
 \begin{aligned}
 \mathcal C_6 &=2s p_1+2(y-vs)p_4+
              t(R_6-\mathbf q_6^t p)+t^2 L_6,\\
 \mathcal C_5 &=2s p_2+2(x-us)p_4+
              t(R_5-\mathbf q_5^t p)+t^2 L_5,\\
 \mathcal C_3 &=2s p_4+t(R_3-\mathbf q_3^t p)+t^2 L_3,\\
 R_6 &=2zx-4u xy-2v x^2+2s(-u z+U_{11}y+U_{12}x)+s^2 V_6,\\
 R_5 &=y^2-2u x^2+2s(-v y+U_{11}x)+s^2 V_5,\\
 R_3 &=x^2-2u sx+s^2\zeta,\\
 L_i &=t\ell_i-sD_i-q_{i+3}z-q_{i+5}y-q_{i+6}x.
 \end{aligned}                                                       \tag{9}
$$
The indices of $p$ are the original entries of $I$. Equation (9)
is just (7) evaluated with (8), with the powers of $t$ inserted to
obtain degree three. We will analyze every point on $t=0$, including
the point giving the real degree jump.

## 5. Two simple projective points and a double point

On $t=0$, if $s\ne0$, take $s=1$. Then (9) requires
$p_1=p_2=p_4=0$. By (8) this means
$$
               x=\omega A,\quad y=\omega B,\quad
               p_0=2\omega,\quad
                   \omega(\omega AB-\rho)=0.                       \tag{10}
$$
Both roots are simple. More precisely the three rows have rank two
in the variables $x,y$. To see this, the lower three-coordinate
block of $Q^{-1}$ has rank two, with kernel spanned by $(A,B,C)$,
by multiplying by $Q$ and using $q_0=0$. The map
$(x,y)\mapsto(x,y,xy-dy-ex)$ modulo this line has invertible derivative
at (10), since the equation on the line in (10) is simple.
Finally the linear map from $(p_1,p_2,p_4)$ to the three leading
rows in (9) is invertible at $s=1$.

Take the linear combination of the three rows at each point with
coefficients $(A,B,C')$, where
$$
                   C'=C+vA+uB-Ay-Bx .
$$
This kills the $x,y$ derivatives since
$A p_1+B p_2+C p_4=0$ identically on $t=0$. Its derivative in $t$ is
$$
 A R_6+B R_5+C' R_3
       -2(D_0+q_3 z+q_5 y+q_6 x)
       -2\omega(A q_6+B q_5+C' q_3),                                \tag{11}
$$
with the $R_i$ evaluated at (10), $t=0$. Indeed the first row of
(8) gives the derivative of the $p$ combination. At $\omega=0$ this
is precisely $4AB+h_0r\zeta-2D_0$, nonzero by (4). At
$\omega=\rho/(AB)$ it is affine in $q_6$ of slope $-4\omega A$,
because of (3) and the fixed $U_i,V_i$ in §1. Thus we may require
both projective points to be simple by taking $|q_6|$ sufficiently large.

On $t=s=0$ the leading rows are $2y p_4,2x p_4,0$, with
$p_4=2xy\det P/\det Q$. This gives just the two coordinate axes.
On the chart $x=1$ solve $\mathcal C_3=\mathcal C_5=0$ near
$y=s=t=0$ for $t,y$ in terms of $s$. Indeed the first derivative
of $\mathcal C_3$ is $dt$ there, and the $y$ derivative of
$\mathcal C_5$ is $4\det P/\det Q$. The solutions have
$t=O(s^2)$ and $p_4=O(s^2)$. Therefore $t=O(s^3)$ by the
$\mathcal C_3$ equation. Equation (8) gives
$$
        (p_0,p_1,p_2)^t=2sP^{-1}(0,1,0)^t+O(s^2).
$$
Consequently $\mathcal C_6=4s^2(P^{-1})_{11}+O(s^3)$, using
the row and column indexed by $1$ among $0,1,2$.
This coefficient is nonzero because $(P^{-1})_{11}=-B^2/\det P$.
The $x$ axis is exactly a double point of the intersection.

## 6. The triple point, with its transverse parameter

On the chart $y=1$ solve $\mathcal C_6=\mathcal C_5=0$ for $x,t$
in terms of $s$. At $x=s=t=0$ the $x$ derivative of $\mathcal C_6$
is $4\det P/\det Q$, while the first derivative of $\mathcal C_5$
is $dt$. Write the analytic expansions
$$
   x=\xi s+O(s^2),\qquad t=T_2s^2+T_3s^3+O(s^4),\qquad
      p=sU'+s^2V'+s^3 W'+O(s^4).
$$
The primes distinguish vectors from the fixed Laurent entries in §1.
Set $l=u-d$ in this section. At the first two orders,
$$
 \begin{aligned}
 U'_4 &=0,\qquad U'_{012}=2P^{-1}(0,0,1)^t,\\
 \xi&=d+(C U'_0+q_5 U'_1+q_6 U'_2)/2,\qquad
                       U'_2=-2A^2/\det P\ne0,\\
 V'_4&=-U'_1,\qquad T_2=-2U'_2\ne0 .
 \end{aligned}                                                       \tag{12}
$$
Indeed the first row of (9) kills the first-order $p_4$ term.
Then (8) gives the vector and its last-row equation gives $\xi$.
The second orders of the first two rows of (9) give $V'_4,T_2$.

The remaining row on the graph is
$$
                  \mathcal C_3=s^3(a_*+b_*s+O(s^2)),\qquad
        a_*=-2U'_1-T_2(q_3U'_0+C U'_1+q_5U'_2).                   \tag{13}
$$
In particular its third-order coefficient is affine in $q_5$ with
nonzero slope $2(U'_2)^2$, independent of $q_6$. Denote its unique
zero by $q_5^*$.

We need a nonzero fourth-order coefficient at this zero. We give
the details to track dependence on upper and lower entries.
At fixed $q_3,q_5$, the entries $V'_{012}$ are at most affine
in $q_6$, because the first three entries of (8) at second order
give
$$
 P V'_{012}=2\xi(0,1,0)^t-(C,q_5,q_6)^t V'_4
               -T_2(l\mathbf q_3+\mathbf q_5)_{012}.
$$
Here $q_7$ is independent of $q_6$ by (3). The third order of
the first two rows of (9) gives
$$
 \begin{aligned}
 0&=2W'_4+2(V'_1-v V'_4)
            +T_2\big(-\mathbf q_6^t U'
                 +2U_{11}-2u l+(2l-4u)\xi\big),\\
 0&=T_3+2(V'_2-u V'_4)+2\xi V'_4
                 +T_2(-\mathbf q_5^t U'-2v).
 \end{aligned}
$$
Thus $W'_4,T_3$ are at most affine in $q_6$, since $U'_4=0$ and
$q_8$ is affine. The fourth-order coefficient in (13) is
$$
 b_*=2W'_4
      +T_2\big(-\mathbf q_3^t V'+\xi^2-2u\xi+\zeta\big)
      -T_3\mathbf q_3^t U' - T_2^2(q_6 l+q_8).                    \tag{14}
$$
The sole quadratic contribution in $q_6$ is $T_2\xi^2$.
Its leading coefficient is $T_2(U'_2)^2/4\ne0$. In particular,
after taking $q_5=q_5^*$ we can make $b_*$ nonzero while retaining
all the conditions in §5 and both matrix guards by taking $|q_6|$
large enough.

All tests (10)–(14) use only entries fixed by §1 and
$q_3,q_5,q_6$. In particular the seven linear terms $\ell_i$,
the constant $\gamma$, and the target entries below 31 cannot
affect any of the nonvanishing tests. For the dependence on the
target note that $q_8$ reaches precisely drop 13 of $Y$, and all
other entries with larger subscripts in (8)–(9) drop out of
(10)–(14).

## 7. Properness and the degree jump

Choose any $q_3$ with $\det P\ne0$. At $q_5=q_5^*$ take $q_6$
as in §6, then restrict to a small interval of $q_5$ on both sides
of $q_5^*$. For $q_5\ne q_5^*$ the four intersection points at
infinity have multiplicities $1,1,2,3$ by §§5–6. In particular
the three projective cubics have no positive-dimensional component.
Such a component would meet the hyperplane at infinity, which has
only isolated points of the intersection. Bézout's theorem gives
$27-1-1-2-3=20$ affine solutions counted with multiplicities over
the complex numbers, with no loss since (6) and (8) are global
linear eliminations. At $q_5=q_5^*$ the multiplicity of the last
point is four, giving 19 affine solutions instead.

At any fixed parameters off the crossing with the stated guards,
the map of eight variables to the left sides of (1), in their
gradient and defect coordinates, is proper even over the complex
numbers. In fact, along a sequence with values remaining bounded
take limiting values. Move these values to the right sides of
(6)–(7). The same local eliminations at every point at infinity
remain valid near the limit data. At the two simple points their
unique nearby solutions are the points at infinity themselves.
At either axis the last reduced row is a fixed power of $s$
times a nonzero unit, uniformly near the limit parameters, and
$s=0$ gives only the point at infinity. Thus no affine sequence
can escape. If the three reduced variables remain bounded the
eliminated variables stay bounded by (6) and (8). The same proof
works uniformly for compact changes of all lower data and shifts
and for upper parameters ranging over compact subsets of either
open side. In particular the signed degree on either side is
independent of all the lower target rows and constant shifts.

It remains to compute a difference of **real signed degrees**.
Hold the remaining data fixed and move $q_5$ across $q_5^*$.
At the $y$ axis the factor in parentheses in (13) has nonzero
$s$ derivative $b_*$ at the crossing. Its unique nearby zero
$s(q_5)$ is real, with nonzero derivative since
$\partial_{q_5}a_*=2(U'_2)^2$. Off the wall, $t=T_2s^2+O(s^3)$
is nonzero with the same sign on both sides. This is exactly one
escaping real affine solution, regular on each side. Every other
solution stays bounded by the same local descriptions and
compactness of projective space.

The local sign changes across this escape. Indeed use the projective
chart with variables $(x,t,s)$ and rows
$(\mathcal C_6,\mathcal C_5,\mathcal C_3)$. Its first two pivots
keep their signs, and the last derivative on the solved graph has
the sign of $s^3(b_*+o(1))$. The change from these coordinates to
the affine coordinates $(x/t,1/t,s/t)$ has determinant of magnitude
$|t|^{-4}$ with a fixed sign. The rows are divided by $t^3$, also
giving a fixed sign since $t$ keeps its sign. Returning to the eight
rows only introduces the signs of the nonsingular eliminated block
and fixed permutations, all unchanged. On a sufficiently large
fixed ball the remaining degree is constant by homotopy invariance,
even if there are critical points in the ball. To choose this ball
first enclose all finite solutions at the wall, then use compactness
and the classification of all escaping sequences to shrink the
parameter interval so the only solution outside it is the one just
described.

Hence the two degrees differ by two in absolute value. Both are
even by the complex degree at regular real values. At least one is
nonzero, of magnitude at least two. Its sign and value persist on
a small open set of $(q_3,q_5,q_6)$ by the uniform properness already
proved. This proves the assertions on (1).

## 8. Which side works, without an unknown degree

We now compute the degree itself, including on the wall.
Orient the reduced problem by the three affine variables
$(x,y,s)$ and the rows $(\mathcal C_6,\mathcal C_5,\mathcal C_3)$
at $t=1$. Put $D_*=\det P/\det Q$. Under the same simple-point
and matrix guards as above (and $b_*\ne0$ when $a_*=0$),
the reduced real degree is
$$
         \boxed{\operatorname{sgn}(AB D_*)+
                        \operatorname{sgn}(a_*/\det Q)}.             \tag{15}
$$
Here $\operatorname{sgn}0=0$. Thus on the wall the absolute
degree is one, and choosing
$\operatorname{sgn}(q_5-q_5^*)=\operatorname{sgn}(AB\det P)$
gives absolute degree two. These are explicit sufficient choices
for every lower target. Properness at the wall follows by the
same argument as in §7, keeping $q_5=q_5^*$ so that the order
four persists. A fixed permutation and the determinant sign
from the eliminated rows may change the total orientation,
without affecting existence.

**Proof.** For a large positive number $R$ take the value
$R(\lambda,\mu,1)$ of the reduced map. Let
$$
 f=\mathcal C_6-\lambda\mathcal C_3,\qquad
 g=\mathcal C_5-\mu\mathcal C_3,\qquad
 B_*= C+vA+uB+A\lambda+B\mu .
$$
On $t=0$ the exact leading relation is
$$
               s(A f+B g)=(Ay+Bx-B_*s)\mathcal C_3 .
$$
Choose $B_*$ away from $0,2\rho$, then vary $\lambda$ along
this fixed choice to avoid finitely many exceptional values.
Every possible unbounded inverse must tend projectively to
$f=g=t=0$. A bounded inverse is impossible as $R$ diverges.
We compute the signed contributions in the corresponding
projective charts by solving the two equations $f=g=0$ first.
The remaining scalar is $\mathcal C_3/t^3$.

In the chart $s=1$ the two points (10) have $p_4=0$.
The $(x,y)$ block of $f,g$ is invertible there by §5, since the
projection along $(\lambda,\mu,1)$ is transverse to the
leading rank-two plane, exactly $Ay+Bx\ne B_*$. Their curves
have $\mathcal C_3$ of order one in $t$ by (11). Thus the
scalar has a pole of order two. The two real signs cancel
if present, since the chart-to-affine determinant has constant
sign and the first two equations contribute the factor $t^{-6}$.

The other points in this chart are on $y=(B_*-Bx)/A$.
There $f$ is a cubic of leading coefficient
$4D_*(B/A)^2$. It has no common zero with $p_4$ since any
such point would be in (10). Its roots are simple for general
$\lambda$, since $f$ varies by $-2\lambda p_4$ on the fixed
line and the resulting rational function has only finitely
many critical values. At each real root the $(x,y)$ determinant
of $f,g$ is $(2A/B)p_4 f'$, where the prime takes the derivative
on the line. The remaining scalar has principal part
$2p_4/t^3$. There is just one real inverse on this branch.
The determinant of $(x,y,t)\mapsto(x/t,y/t,1/t)$ is $-t^{-4}$,
so its sign contribution is $\operatorname{sgn}((A/B)f')$.
Summing over the real roots gives $\operatorname{sgn}(AB D_*)$.

At $x=1$ solve $f=g=0$ for $(y,t)$ in terms of $s$. The
$t$ derivative in $f$ at the axis is $-2e-\lambda\ne0$
and $g_y=4D_*$. At $t=0$ after solving $g=0$, one has
$p_4=O(s^2)$ and $f=4s^2(P^{-1})_{11}+O(s^3)$ by (8)–(9).
Hence $t$ has order two with nonzero leading coefficient.
Now $\mathcal C_3=t+O(s^3)$ and the scalar has a pole of
order four. Its signed contribution again vanishes.

At $y=1$ the $(x,t)$ determinant of $f,g$ is $4D_*$.
On the solved curve $t=T_2s^2+O(s^3)$ with $T_2=4A^2/\det P$.
The leading nonzero term of $\mathcal C_3$ in (13) is unchanged.
Indeed replacing the two previously solved equations changes
$(x,t)$ by at most a constant times the old residual
$\mathcal C_3$, and the first derivative of this residual
vanishes at the axis. The order-four case gives a pole of
order two and zero net contribution. Otherwise the scalar
has principal part $(a_*/T_2^3)s^{-3}$. The determinant of
$(x,t,s)\mapsto(x/t,1/t,s/t)$ is $-t^{-4}$. Thus this end
contributes $\operatorname{sgn}(D_*a_*/T_2)$,
which is the second sign in (15).

These are all points since on $s=t=0$ the first two equations
force $xy=0$. Each curve above is smooth with the indicated
nonzero derivative pivots. A pole $c/z^k$ times a real analytic
unit tending to one gives a single real branch for odd $k$ and
zero or two oppositely signed branches for even $k$ at large
positive levels. All counted solutions are then regular. This
proves (15) without using a count at a presupposed real target.

## 9. Independent verification and limits of transfer

[An exact check](eight_log_check.py) computes the rows by polynomial
division and also from the ungrouped gradient. It checks the
reduced equations at a degree-three interpolation grid,
recomputes the two axis orders as formal jets and solves the
affine rational examples by Gröbner bases and real root isolation.
Use Python with SymPy and assertions. See [the replay](eight-log-replay.txt).
The examples at $q_5=-1,0,1$ have real signed counts
$-2,-1,0$, respectively, in the reduced orientation. The
degree-zero example itself has six real solutions. The signed
sum alone cannot test emptiness there.

This is a uniform result on the weak problem. Without the
seven low residuals and both product positions, the covered
targets need not come from seven genuine products. Consequently
(15) gives no comparison of joint worst errors between budgets.
The comparison problem must account for the full output closures.
