# Nine intersections and real directions of an A escape

Work at degree 32 in [the conditioned transition](CONDITIONED-TAIL.md) and [the shared-prefix calculation](SHARED-PREFIX.md). Use monic
centered output modulo $E=\langle 1,X,X^2,X^4\rangle$. Fix the
24 coefficients $Y_{30},\ldots,Y_7$. Write $y=(Y_6,Y_5,Y_3)$
for the other three. Here "general" allows deletion of a proper
algebraic subset over the field of definition of the chosen linear form.

**First conclusion.** Fix any real linear form
$\psi(y)=\alpha Y_6+\beta Y_5+\gamma Y_3$ with $\gamma\ne0$.
For general high coefficients (allowed to depend on the form)
and **every** prescribed real value $\eta$, actual A solutions of
$\psi(y)=\eta$ exist with arbitrarily large positive or negative
constant c of the mean in the normalized chart. They arise from a
specified diagonal limit of the two quartic factors. Its nine complex
intersections are simple, and the total number of real limiting data
including the positive squared scale is odd. The assertion also works
with $\psi(y)=Y_5$, replacing nine by five.

**Second conclusion.** For a general high target, the curve in the
real projective plane of directions obtained from this diagonal has
a nontrivial mod-two loop. Except at finitely many points of the
curve's normalization, the indicated real directions give whole open
angular neighborhoods of real regular A lifts for large radius, with
the oriented sign of the direction specified below. This is a statement
about a particular class of lifts. General high targets already have
a four-low-coordinate exterior theorem, as used in J43 §2. Nothing
here asserts a degree on the whole interior or excludes a bounded
joint hole.

## 1. Equations regular at the diagonal

Write $Y=S^2+R$, S the polynomial part of the monic square root,
$$
 x=S_{14},\quad y_*=S_{13},\quad z_*=S_{11},\quad
 r_j=[X^{-1-j}] (R/S),\quad \tau=r_0,\qquad
 L=X^4+kX^2+lX.
$$
The prescribed high coordinates are equivalently $S_{14..0}$
and $r_{0..8}$, by triangular change. Let e be another monic
quartic in $E_+$, where the plus excludes the constant. Put
$$
 \mathcal T(a,b,c)=\mathrm{res}(S/(abc)),\quad
 h=\mathcal T(L,L,e),\quad h_e=\mathcal T(L,e,e),\quad
 \lambda=\frac{\mathrm{res}(S/(Le))-\omega h}{h_e},
\quad J=(L+\omega)(e+\lambda),\quad H=[S/J]_{>0},\quad G=HJ,\quad T=HL .
$$
Use $\omega$ as a parameter. Throughout, $\mathrm{res}$ is
coefficient $-1$ at infinity and $h h_e\ne0$.
The formula for $\lambda$ makes $\mathrm{res}(S/J)=0$
because the second-order reciprocal corrections have degree at most
zero with the next slot absent. Also $\mathrm{res}(H/L)=h$
and $\mathrm{res}(H/e)=h_e$. Thus the angular linear equation
of CONDITIONED-TAIL need not be solved by division by $h-h_e$.

For $K>0$ retain the quantities of that note:
$$
\begin{aligned}
 \mu&=\{\mathrm{res}(Y/G)+K\mathrm{res}(T^2/G)\}/h_e,\qquad
 \delta=-\mu/(2K),\\
 V&=\tfrac12[(Y-G^2+KT^2-\mu HT)/G]_{>0},\quad M_*=G+V,\\
 F&=Y-M_*^2+K(T+\delta H)^2,\qquad D=[F/H]_+,\quad M_0=[D/L]_{>0},\\
 b_i&=\psi_i\big(D-(L+\delta)M_0\big),\qquad
 \psi_i(A)=A_i-L_iA_4,\quad i=2,1.
\end{aligned}
$$
The $\psi_i$ above are the two coefficient projections and are
unrelated to the chosen low form $\psi$.
For $t=1/c$ the full high equations are
$$
 \begin{split}
         2(\omega-\delta)(e_i-L_i)&=t b_i\qquad(i=2,1),\\
              \mathrm{res}(F/T)&=\mathrm{res}(F/H)=0 .             \tag{1}
 \end{split}
$$
These expressions use only the fixed high coefficients. In fact
the first two equations and the T residue match all slots through
degree 9 using the free T coefficient. The H coefficient matches
degree 8, and then the H residue matches degree 7. This follows by
the division in CONDITIONED-TAIL (2)–(4), since every term on the
right of its (2) has zero residue after division by H as well.

For the low output itself use Y with the three entries temporarily
zero. Write $\mathcal P$ for removal of the T and H columns by
slots 12 and 8, followed by selection of $6,5,3$ in that order.
Then on (1) the actual output is $y=-g/t^2$, where
$$
 m=t M_0-2e,\qquad
 g=\mathcal P\left(t^2 F-2tM_*-1-tH(L+\delta)m+\frac{m^2}{4K}\right).
                                                                    \tag{2}
$$
The minus sign is important. The expression is the scaled
**target minus constructed output** with the three target entries
zero. Thus use $\psi(g)=-t^2\eta$ for the prescribed test.
When $t\ne0$ the reconstruction is the actual A pair with mean
$M_*+c$ and half-difference
$\sqrt K(T+\delta H-m/(2Kt))$. The prefix and first product
require $h,h_e\ne0$ and no division by the distance $e-L$.

## 2. Central equations

At $e=L$ put
$$
 h=\mathrm{res}(S/L^3),\quad B=\mathrm{res}(S/L^2),\quad
 C=\mathrm{res}(S/L),\quad R_j=\mathrm{res}(R L^j/S)\quad(j=1,2),
 \qquad s=B/h .
$$
The notation $R_j$ in this section denotes these two residues,
not coefficients. Then
$$
\begin{aligned}
 h\,\mathrm{res}(F/H)&=\Gamma=hR_2+BR_1+\tau C,\\
 4Kh\,\mathrm{res}(F/T)&=\mathcal Q
   =-h^2K^3+(B^2-4h C)K^2+(4hR_1+2B\tau)K+\tau^2.                 \tag{3}
\end{aligned}
$$
Here is a verification. One has $s=\omega+\lambda$ and,
with $Z=[H/L]_{>0},u=\tau/h$,
$$
   \mu=u-sK,\qquad M_*=S-S(0)+(KH-uZ)/2 .
$$
Indeed $\mathrm{res}(Y/G)=\tau$ since $(S-G)^2/G$ has no
residue. Expanding $T^2/G$ to the required slots gives the two
formulas. Put $D'=S-G$. Division by T now gives
$$
            \mathrm{res}(F/T)=R_1+s\tau-KC+hK\delta^2-hK^2/4 .
$$
For instance $R/(HL)=(R/S)(J/L+D'/(HL))$ and
$\mathrm{res}(SZ/(HL))=0$ by the gap in $D'$ and in Z.
Division by H gives
$$
 \mathrm{res}(F/H)=\mathrm{res}(R/H)+u\,\mathrm{res}(D'Z/H).
$$
The first summand is $R_2+sR_1+\tau(\omega\lambda+D'_{8})$.
Also $C=\omega\lambda h+\mathrm{res}(D'/L)$, and
$\mathrm{res}(D'/L)=\mathrm{res}(D'Z/H)+h D'_{8}$.
This proves (3).

At $t=0,\ e=L$, (2) gives $g=\mathcal D/K$ with
$$
 \mathcal D=\left(4k-x,4l-y_*,-z_*+2xl+2y_* k-4kl\right).           \tag{4}
$$
Indeed $H=[S/L^2-s S/L^3]_{>0}$ there, and $\mathcal D$
is just the projection of $L^2$ along H. In particular the
actual limiting direction of y is **minus** $\mathcal D$.

## 3. Counting the intersections

Take $\tau r_1\ne0$ and $H_0=z_*-3xy_*/4\ne0$. Put
$a=k-x/4,\ b=l-y_*/4$. Thus
$$
 h=H_0+12ab,\qquad
 \mathcal D=(4a,4b,-H_0+y_*a+xb-4ab).
$$
Moreover
$$
 R_1=r_4+k r_2+l r_1,\qquad
 R_2=r_8+2kr_6+2lr_5+k^2r_4+2klr_3+l^2r_2 .
$$
The bidegree of $\Gamma$ in $(k,l)$ is $(5,4)$, with
$$
       [k^5]\Gamma=\tau(6l-y_*),\qquad [l^4]\Gamma=-4r_1 .          \tag{5}
$$
Indeed the first comes from $C=[v^{13}]
(v^{16}S(1/v))/(1+kv^2+lv^3)$. Its possible $l^4$ term
vanishes by the missing linear slot of the reversed S. The fourth
power of l in $\Gamma$ comes from
$[l^3]B=-4$ times the linear part of $R_1$.
The other terms have the claimed bounds by the same expansions.

For $\gamma\ne0$, the equation $\psi(\mathcal D)=0$ has the form
$$
           (v-\gamma a)b=\gamma H_0/4-u a,\qquad
       u=\alpha+\gamma y_*/4,\quad v=\beta+\gamma x/4 .
$$
Assume $4uv-\gamma^2H_0\ne0$, so this is a smooth graph
between projective lines. Its point at $a=\infty$ has
$l=y_*/2+\alpha/\gamma$. Exclude $2y_*+6\alpha/\gamma=0$.
By (5) this point misses $\Gamma$, as does the unique point with
$b=\infty$. There is no simultaneous infinite point on the graph.
Thus substitution of b in $\Gamma$ and clearing
$(v-\gamma a)^4$ gives degree nine, without a root at the pole.
For $\psi(y)=Y_5$ instead set $l=y_*/4$. The degree in k
is five with leading coefficient $\tau y_*/2$, assumed nonzero.

The coefficient $S_3$ occurs only as an additive term
$\tau S_3$ of $\Gamma$. On the graph the other terms form a
nonconstant rational function, so a general $S_3$ gives simple
solutions and avoids the finitely many zeros of h. In the graph
case h is not identically zero there for general data (for example
take $u\ne0$). In the $Y_5$ case h is the nonzero constant
$H_0$. This proves transversality of the two equations in k and l.

One can simultaneously require that at **every** intersection
the cubic $\mathcal Q$ have simple roots. To see this, regard
the incidence over the graph with $\Gamma=0$ as parametrized
by a, the free high data except $S_3$, and the rational solution
for $S_3$. This is irreducible on the indicated opens.
The coefficient $r_4$ varies $R_1$ freely, and varying
$r_8$ then varies C freely by (3) with $\Gamma=0$, since
$h\tau\ne0$. Thus the two middle coefficients of the cubic
can be prescribed arbitrarily. Setting them to zero proves the
discriminant is not identically zero there. The failure set projects
to a lower dimensional subset of the high data, since the incidence
has generically finite fibers of the size just proved. The same
argument holds on the horizontal line for $Y_5$.

Every real intersection gives an odd number of positive K since
$\mathcal Q(0)>0$, its leading coefficient is negative, and its
roots are simple. Choose any $\omega$ distinct from all the
finitely many resulting values of $\delta=(B-\tau/K)/(2h)$.
At $t=0$, the five equations (1), $\psi(g)+t^2\eta=0$
have invertible derivative in $(e-L,k,l,K)$. The first two
diagonal pivots are $2(\omega-\delta)$, then use (3), (4)
and transversality. This proves the first conclusion by the
implicit function theorem. In particular these are real branches
as $t\to0$ from either side. The threshold for nonzero t may
depend on $\eta$.

## 4. Projective directions

Compactify $\Gamma=0$ in $\mathbb P^1\times\mathbb P^1$.
The three forms in (4), homogenized to bidegree $(1,1)$, have
no common zero. At the two affine linear zeros use $H_0\ne0$.
With just one infinite coordinate use the corresponding first
or second entry. At the double infinity use the last entry.
Thus they give a morphism to $\mathbb P^2$, also on the
normalization of the reduced curve. There are no extra components
at infinity by (5). For general fixed high coefficients and a
general line in the plane, §3 gives exactly nine simple intersection
points in the smooth affine part. This follows with the order of
generic choices just stated since all the exclusions are algebraic
in the line and the high coefficients together.

There are an odd number of real inverse images of that projective
line. The real locus of the normalization is a finite union of
circles, and intersection modulo two with a transverse projective
line detects the nonzero class in $H_1(\mathbb{RP}^2;\mathbb F_2)$.
Hence at least one of these circles has nontrivial projective image
in homology. The argument uses the real curve of directions. It
does **not** assume a continuous choice of a positive cubic root
around its infinite points.

## 5. The transverse angle and regular lifts

At a general real point of the central curve take a simple positive
K. Use the local projective coordinates
$$
       a(g)=-g_5,\qquad p(g)=(g_3-g_5)/a(g),\qquad v(g)=g_6/a(g).
$$
Here the subscripts refer to powers, and we work with $g_5\ne0$.
Assume p varies along the central curve. Freeze this angle to
a nearby value P. We will show the transverse motion in v gives
all directions in a neighborhood. A radial coordinate positive at
the center can be used instead by changing the signs of the three
expressions together as needed.

Introduce $r=2(\omega-\delta)$ and $z=t/r$. Use the equations
$$
    e_i-L_i=z b_i,\qquad \omega=\delta+r/2,\qquad
    \mathrm{res}(F/T)=\mathrm{res}(F/H)=0,\qquad p(g)=P ,
       \qquad t=rz.                                                \tag{6}
$$
They are analytic at $z=0$ for **every finite r**, including zero.
At $z=0$ first solve the diagonal equations as in §3, then solve
for $\omega$ since $\delta$ there is independent of $\omega$.
In particular the derivative in the six unknowns is invertible.
The chart solutions are analytic locally in $r,z,P$, and also
in the high target. Put $a_0=a(g)|_{z=0}$ and $v_0=v(g)|_{z=0}$.
Both depend on P but not r. The first variation is
$$
                     v(g)=v_0+z(A+B'r)+O(z^2).                     \tag{7}
$$
To check affinity in r, write the exact identities
$$
\begin{aligned}
 H&=[S/(Le)-\omega S/(L^2e)-\lambda S/(Le^2)]_{>0},\\
 \mathrm{res}(T^2/G)
   &=\mathrm{res}(S/e^2)-2\omega h_e-2\lambda \mathcal T(e,e,e),\\
 M_*&=S-S(0)+\tfrac K2[S/e^2-2\omega S/(Le^2)-2\lambda S/e^3]_{>0}
                      -\tfrac\mu2[S/(Le^2)]_{>0}.
\end{aligned}
$$
They follow by the same degree truncations as §2, using $S-G$
of degree at most eight with slot seven absent. Thus $H,\delta,M_*$
are affine in $\omega$ for fixed $L,e,K$, and their values on
the diagonal are independent of it. In the linearized equations
at $z=0$, $d(e-L)/dz$ is fixed independently of r. The remaining
diagonal derivatives for the two residues and p in $k,l,K$ are
independent of r, and the terms from the prescribed difference,
as well as from $dt/dz=r$, are affine in r. There is no contribution
from $d\omega/dz$ to these rows. The same description applies to
the v row, proving (7).

Both coefficients $A,B'$ are generically nonzero. Here we include
the form $\psi$ neither as a variable nor as an extra equation.
The incidence of the two residues at the diagonal is rational on
the indicated open. Take $r_4,r_8$ as the two dependent
labels, with $k,l,K$ and the remaining high labels free:
the first equation has slope 1 on $r_4$, then $\Gamma$
has slope h on $r_8$. This parametrizes the whole required
incidence without the extra denominator. Thus a single nonzero
rational calculation for (7) suffices for general data.

In [psi_escape.py](psi_escape.py) ([replay](psi-replay.txt)) use $S=X^{16}+X^{13}+X^{11}$,
$r_{0..8}=(1,1,0,0,0,1,1,1,0)$,
$k=l=0,\ e=L=X^4,\ K=1$. Then
$g=(0,-1,-1),\ P=0,\ r=2\omega+1$. The columns use
$(k,l,e_2,e_1,K,t)$. Differentiate (1) in the order
$t b_i-2(\omega-\delta)(e_i-L_i)$ for $i=2,1$, the T and H
residues, then $g_3-g_5$. At $\omega=0,1$ respectively the
determinants in the first five columns are 9 and 81. Holding
$\omega$ constant gives total derivatives of $g_6$ with
respect to t equal to $5/2,-1/2$ respectively. These derivatives
are unchanged at first order by varying $\omega$, as seen above.
Consequently $(A,B')=(9/2,-2)$. The calculation uses rational
first jets, with SymPy only for polynomial arithmetic and linear
algebra. Run Python with assertions enabled. The sample verifies
an identity test on the incidence. It need not satisfy every
generic condition in §3.

For general high data the exceptions to these tests on the central
curve are finite. Indeed the irreducible incidence just parametrized
has dimension one more than the high base, so the proper algebraic
failures have fibers of dimension at most zero over a general base.
The nonsimple cubic and $h=0$ cases are also excluded generically
on each curve component, by §3 with a general line.

Here is the angular assertion precisely. Assume $a_0>0$, changing
the sign of a and using the corresponding projective coordinates if
necessary. Prescribe $a(g)/t^2=\rho\to+\infty$,
$p(g)=P,\ v(g)=V$, with $(P,V)$ tending to the chosen central
values. Put $\epsilon=\rho^{-1/2}$. The remaining equations are
$$
                    rz=\pm\epsilon\sqrt{a(g)},\qquad v(g)=V.
$$
Take a subsequence. If $|V-v_0|/\epsilon\to\infty$, put
$d=V-v_0,\ z=dZ,\ r=(\epsilon/d)R$. The limiting equations
are $RZ=\pm\sqrt{a_0},\ ZA=1$, with invertible derivative.
If instead $(V-v_0)/\epsilon\to w$ is finite, put
$z=\epsilon Z$. The limits are
$rZ=\pm\sqrt{a_0},\ Z(A+B'r)=w$.
Choose the sign for which $w\ne\pm\sqrt{a_0}B'$.
Then $Z=(w\mp\sqrt{a_0}B')/A\ne0$, r is finite and nonzero,
and the determinant is $ZA\ne0$. Divisions by d or $\epsilon$
in these equations are analytic by (7).
In either case the implicit function theorem gives actual
solutions for all sufficiently late terms, and local smooth
sections for the full target including the high coordinates.
At finite parameters all conversions used here are smooth with
$rz\ne0,\ K>0,\ hh_e\ne0$. Hence these are regular A solutions.
A contrary sequence proves the asserted neighborhood and uniform
large-radius threshold near each good central direction.

Consequently the closure of the projective directions supplied by
these particular regular branches contains a nontrivial mod-two
loop by §4. An open set of projective directions with neither sign
so covered must avoid that closure, and cannot itself contain an
essential projective loop by the intersection pairing on the real
projective plane. This statement about directions does not supply
an intersection number at finite radius.
