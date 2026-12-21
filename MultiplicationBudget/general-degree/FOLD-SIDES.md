# The local missing side at the lower fold can be chosen

Use [both conormal transfers](FOLD-TRANSFER.md). Fix either mark of a general
real horizontal upper fold. For **each** of the two transfer rules
there is a real affine line in the $w'_T,w'_H$ plane along which
the ordinary lower C fold has opposite local missing sides on the
two tails. **Every sufficiently distant output on the same line
has other regular realizations in all three charts A, B and C**
by [the all-axis theorem](../degree32/function-field-abc/J15/README.md).
The degree-16 entry varies with nonzero slope by §4 and all higher
entries stay fixed, so its weighted magnitude strictly dominates.
This holds on both tails and for all four choices. This leaves every entry of the chosen common conormal
jet unchanged. The two marks can take independent readouts. This
is a statement about a marked germ. It gives no exposed wall of
the full real image on its own.

## 1. Choosing the line

Stay in the original ordered lower coordinates of [CUBIC-LINE](CUBIC-LINE.md). Use
the coefficient directions in $E=\langle1,X,X^2,X^4\rangle$, and
$E^+$ for its constant-free part. Write
$$
\begin{split}
 T&=HL,\quad M=T+m_H H+m,\quad N=qH+n,\quad D=H+d,\\
 P&=M^2-N^2,\quad
 Z=D(P+u_T T+u_H H+e)+w_T T+w_H H+e_0,
\end{split}
$$
where $m,n,e\in E^+$, $d,e_0\in E$. The coefficients of the
prefix, M,N and D are fixed by the selected transfer.
The eleven equations make $u_T,u_H,e$ and the conormal $\nu$
affine in $(w_T,w_H)$. Conormal changes vanish on degrees at most
22 and at 24. The latter follows from the equation on $DH^2$,
whose leading degree is 24 and whose degree-23 entry vanishes.

Take the line through $(0,0)$ in the direction
$$
          (b,c)=(\partial_{w_H}u_T,-\partial_{w_T}u_T).
$$
On this line $u_T$ stays fixed, and the displacement in the source
is a constant vector r. Denote the line parameter by t, independent
of the upper signed spacing. With $A=\partial_t u_H$, $f=\partial_t e$,
the polynomial displacement is
$$
             \Delta Z=D(AH+f)+bT+cH .
$$
Use the same expression as a polynomial of the lower source variables,
keeping $A,b,c,f$ fixed. If $\Phi$ is the lower map and $x_0$ the
initial source, then for all variations x,
$\Phi(x+tr)=\Phi(x)+t\Delta Z(x)$. Write
$J_t=d\Phi(x_0+tr)=J_0+t\,d\Delta Z$.
The leading coefficient of $\Delta Z$ in degree 16 is fixed and
the degree-15 coefficient vanishes. In particular all derivatives
of positive order of $\Delta Z$ have degree at most 14.

The crucial identity is
$$
                     AH+f=AD+\tfrac b2L+\text{constant}.              \tag{1}
$$
For any $p\in E^+$, vary H by $-p/2$, keep L fixed, vary d by
$3p/2$, and vary m by $m_H p/2$. This gives
$\delta D=p,\ \delta T=\delta M=-Lp/2,\ \delta N=-q p/2$.
The terms of highest possible degree in $\delta Z$ combine to
$M(M-DL)p$, of degree at most 24 with no row 23. All other
terms have degree at most 22, since $M-DL\in\Pi_8$ is centered
in degree eight. Therefore $\dot\nu(\delta Z)=0$.
Differentiating $\nu J_t=0$ gives $\nu(\delta\Delta Z)=0$.
The terms $\nu(D\delta H)$ and $\nu(\delta H)$ vanish.
Consequently $\nu((AH+f-bL/2)p)=0$ for every $p\in E^+$.
Subtract $AD$ using $\nu(DE^+)=0$. The remaining factor is in E.
Its constant has zero pairing with $E^+$, and the Gram matrix on
$E^+$ is invertible by the transfer test. This proves (1).

## 2. Only two columns can contribute to the reduced slope

Use the source subspace $\mathscr U$ of eight free coordinates
given by the three e directions and the five $w_H,e_0$ directions.
Its differential image is the eight-dimensional space
$$
                     L_0=DE+E\subset\Pi_{14}.
$$
Indeed $H$ and D agree modulo E, and the pivot degrees are
$12,10,9,8,4,2,1,0$. These columns of $J_t$ are constant in t.

Let $\mathscr W=\ker(\pi_{\ge15}J_0)$, where the projection includes
the 16 rows through degree 30. Rank 30 and $\nu_3=1$ at a single
point of the line imply that these rows are independent. They are
constant in t, so $\dim\mathscr W=15$ and $\mathscr U\subset\mathscr W$.
We claim that the induced pencil
$$
              \mathscr W/\mathscr U\longrightarrow\Pi_{14}/L_0
$$
has slope of rank at most two.

Take a variation in $\mathscr W$ with $\delta H_6=\delta H_5=0$.
The three logarithmic drops $2,3,5$ of Z are $3[H]+2[L]$.
Their derivatives vanish. Thus $\delta L=0$ and $\delta H_3=0$,
so both $\delta H,\delta D$ are in E. Also
$$
                       \delta M+\tfrac12L\,\delta D\in E.              \tag{2}
$$
Indeed divide the differential of Z by $2DM$ at infinity. Its
left side has negative degree. The term involving $\delta D$
from $M^2$ is $(M/D)\delta D/2$ and $M/D=L+\text{constant}+O(X^{-2})$.
After replacing $M/D$ by L the difference has degree at most four
and no cubic term. The term $N\delta N/M$ has the same property.
The term with $u_T\delta D$ gives only negative powers. The
variation $\delta u_T$ in the inner correction can contribute
a constant, which is allowed. The remaining inner and outer
correction derivatives give only negative powers. Taking polynomial
parts gives (2).

Now $\delta M-\delta T$ lies in $E+\langle H\rangle\subset L_0$.
In $\delta\Delta Z$ the term $AD\,\delta D$, the derivative
$AD\,\delta H$, the constant times $\delta D$ and $c\,\delta H$
belong to $L_0$. The remaining terms are
$b(\delta T+L\,\delta D/2)$ by (1), hence also in $L_0$ by (2).
This proves the claim without assuming independence of the two
selected head variations.

## 3. Degree of the kernel test

Take $v(t)=\operatorname{adj}(J_t)e_3$, using the cubic target
unit vector, and
$$
          B(t)=\nu(t)\,D^2\Phi(x_0+tr)[v(t),v(t)] .
$$
These are polynomials. Because $\nu_3=1$ and $\nu J_t=0$, a nonzero
B gives rank 30 and an ordinary fold, and the sign of B gives the
attainable side in the conormal coordinate. Thus the missing side
has the opposite sign. The cubic perturbation has the same sign
as its conormal coordinate.

Use constant source bases adapted to
$\mathscr U\subset\mathscr W$ and output bases adapted to
$L_0\subset\Pi_{14}$. Ordered by the 16 high rows, the seven
remaining low rows and the final eight rows, the matrix is block
triangular with constant invertible diagonal blocks of sizes
16 and 8 at the ends. Its middle block is the seven-dimensional
pencil of §2. The high component of $e_3$ vanishes. Thus v lies
in $\mathscr W$ and its component modulo $\mathscr U$ is of
degree at most two, by the minors of the middle pencil whose
slope has rank at most two. Its component in $\mathscr U$ has
degree at most three by the last eight rows. Constant changes of
bases affect this adjugate computation only by a fixed nonzero
scale and a constant coordinate change.

The Hessian vanishes on $\mathscr U\times\mathscr U$. Its mixed
term with one entry there is constant in t and supported below
degree 15, so $\dot\nu$ annihilates it. The matrix of
$\nu(t)D^2\Phi(x_0+tr)$ on the other directions has entries of
degree at most one in t, since $D^2\Delta Z$ is supported through
degree 14. Therefore
$$
                   \deg B\le\max(2+3,1+2+2)=5 .
$$

## 4. Nonzero leading coefficients

Run [fold_direct.py](fold_direct.py) with python-flint.
The test uses the upper witness of [the transfer note](FOLD-TRANSFER.md#6-exact-verification).
It uses the raw ordered lower chart and computes each cofactor by a row replacement.
If a Jacobian has smaller rank the entire adjugate column is zero.
For rank 30 the normalized right kernel rescaled by a nonzero
cofactor gives the full column. Degree-five interpolation is
justified by §3, and extra values are compared as a check.

| Transfer | Upper spacing sign | $(b,c)$ modulo 1009 | Leading coefficient modulo 1009 |
|---|---|---|---:|
| With $\psi=a\mu_i$ | positive | $(743,-42)$ | 829 |
| With $\psi=a\mu_i$ | negative | $(736,-223)$ | 736 |
| Full annihilator | positive | $(176,-349)$ | 952 |
| Full annihilator | negative | $(67,-184)$ | 335 |

As in the transfer note, the simple upper root and the irreducible
horizontal divisor lift these nonzero tests to generic characteristic
zero. The word positive or negative in the table labels the signed
choices $2,-2$ of the same witness. No ordering of the finite
field is used. On the general real locus each polynomial has
**odd degree exactly five**. Hence its two tail signs differ.
This proves the real assertion for all four choices.

The slopes $A$ at coefficient 16, in the table order, are
$572,360,710,534$. [fold_transfer.py](fold_transfer.py)
calculates the same quintics with a second degree bound. Since
only twelve columns of the Jacobian vary, every cofactor has
degree at most 12. The Hessian and conormal are each affine,
giving the bound 26 without §3. This checks the degree drop in
the witness separately. See [the replay](fold-transfer-replay.txt).

## 5. Five simultaneous folds with the same perturbation

There is a further distinction between parallel tangent spaces
and the actual sides of the different folds. Take the upper fold
and **all four** lower folds above, each at $w'=T+H$. In these
five different target spaces add the *same*
$$
                   p=r_1T+r_2H+\epsilon X^3.
$$
For general upper data one may single out **any** of the five.
There are arbitrarily small perturbations for which the chosen
one has no local real inverse and the other four each have two
local regular real inverses.

Indeed take a nonzero kernel vector $n_i$ at each point and let
$R_i(r)$ be the source vector of the readout $r_1T+r_2H$.
Use the appropriate normalized conormal $k_i$ and map $\Phi_i$.
The five linear forms
$$
             l_i(r)=k_i D^2\Phi_i[n_i,R_i(r)]
$$
are pairwise independent. The first script checks that all ten
determinants are nonzero over the same field at the same witness.
Fixing the noncubic rows locally leaves a scalar equation for
the cubic. Its critical value as a graph over $r$ is
$$
 \epsilon_i(r)=-\frac{l_i(r)^2}{2 k_iD^2\Phi_i[n_i,n_i]}
                            +O(\|r\|^3) .
$$
To verify this, take a fixed source complement to the kernel
containing the two readout vectors. Solve the noncubic equations
in that complement, with scalar parameter along $n_i$.
At zero kernel parameter the solution is the literal readout
change with cubic discrepancy zero. The mixed second derivative
of the discrepancy is $l_i$, and the pure kernel derivative of
order two is the displayed denominator without the factor two.
Contracting with $k_i$ discards the source accelerations. Solve
for the critical point by the implicit function theorem and
substitute to obtain the graph. The locally attainable side is
the sign of the pure second derivative relative to this graph.
Take a nonzero direction annihilating just the chosen $l_i$,
scale it toward zero, and take $\epsilon$ of order $\|r\|^2$
with the chosen missing sign and sufficiently small fixed
coefficient. The other four have strict overlap by their nonzero
quadratic terms. This proves the assertion for local branches.
It uses the same perturbation in the original low coefficient
coordinates even for the cases of maximal matching.

## 6. Cusps and compensation on the lines

In this section $H$ denotes a Hessian in place of the earlier octic.
Write $x(t)=x_0+tr$, $Y(t)=\Phi(x(t))$,
$J=D\Phi(x(t))$, $H=D^2\Phi(x(t))$, $K=D^3\Phi(x(t))$,
$v=\operatorname{adj}(J)e_3$ with the **output** unit vector at
the cubic row, and $B(t)=\nu H[v,v]$, where $\nu_3=1$.

**Theorem.** For general horizontal upper data, each of the four
lines constructed there has exactly five simple complex roots of B,
with an odd positive number of real ones. At each root the marked
map has an ordinary cusp. The whole real target neighborhood of
each real cusp value is attainable in the lower C chart. Moreover
along either nearby punctured portion of the line the same fold
target has another regular real C inverse, arbitrarily close to
the cusp. In particular both local missing directions can be chosen
at compensated folds within one such neighborhood.

The conclusion also holds for the corresponding line through a
general point of the C critical source itself, with no seven-product
hypothesis. Use [the intrinsic construction](FOLD-TRANSFER.md#3-matching-the-extra-coefficient-and-parameterizing-c) and
take the initial terminal coefficients of that point in place of
$(0,0)$. The rank and degree arguments do not change, and the same
witness proves nonvanishing on this enlarged variety.

### Algebraic test on the five roots

For a matrix J let $W=J_{3\gets e_0^t}$ replace its cubic row by
the source unit covector in slot zero. Thus $\det W=v_0$.
For a target vector a let $\widehat a$ set its cubic entry to zero.
Use $e_3^{\rm src}$ for a source unit vector. Consider
$$
 \begin{split}
 U(t)&=\nu H[v,e_3^{\rm src}],\\
 C(t)&=v_0\,\nu K[v,v,v]
      -3\nu H[v,\operatorname{adj}(W)\widehat {H[v,v]}] .
 \end{split}
$$
Each of $B',v_0,U,C$ is relatively prime to B on the generic
parameters. This follows from one calculation at the same upper
witness over $\mathbb F_{1009}$, detailed in the arithmetic check below. Hence at every root
the rank is 30, and $v_0,U,C$ are nonzero.

### Real meaning of this test

Fix a root $t_*$ and work near it. For t near $t_*$ vary the
zero-index source coordinate by s, and solve all output equations
other than the cubic for the corresponding entries of $Y(t)$.
This is analytic by $\det W\ne0$. The remaining cubic discrepancy
is $g(s,t)$ with $g(0,t)=g_s(0,t)=0$. The first two derivatives
of the solved source curve at zero are
$$
          v/v_0,\qquad -W^{-1}\widehat{H[v,v]}/v_0^2 .
$$
Contracting the differentiated identities by $\nu$ gives exactly
$$
       g_{ss}(0,t)=B(t)/v_0^2,\qquad g_{sss}(0,t)=C(t)/v_0^4 .
$$
The transverse derivative of the first scalar derivative is also
nonzero. In the implicit coordinates consisting of s and the 30
noncubic target entries, take the parameter velocity induced by
$e_3^{\rm src}$ at fixed s. Differentiation of the scalar derivative
in this direction, and contraction by $\nu$, give $U/v_0$. These
are the ordinary corank-one cusp conditions.

No classification theorem is needed for the compensation. At $t_*$
the cubic discrepancy has opposite signs at the ends of a sufficiently
small interval about zero. This persists under all small independent
changes of the noncubic target entries and of the desired cubic entry,
proving local coverage. Along the actual line,
$$
      g(s,t)=s^2\bigg(\frac{B(t)}{2v_0^2}+s\,R(s,t)\bigg),\qquad
      R(0,t_*)=\frac{C(t_*)}{6v_0^4}\ne0 .
$$
The implicit function theorem applied to the parenthesis gives a
second, simple root for every sufficiently near $t\ne t_*$. Its
scalar derivative is nonzero, so the full lower chart is regular
there. These are genuine real programs. The marked factors stay fixed
and distinct on the critical line. Shrinking the neighborhood keeps
the regular competitor separate from the exchanged critical point too.

### Arithmetic

Run [fold_direct.py](fold_direct.py) with python-flint. It computes the second and third derivatives along affine
source lines by interpolation of the degree-six polynomial map,
and mixed second derivatives by polarization. For all four cases
the degrees of $B,v_0,U,C$ modulo 1009 were respectively $5,1,2,9$
and all four gcds were one. See [the same replay](fold-transfer-replay.txt).

The interpolation in t uses a proved upper bound. Every entry of
J,H,K has degree at most one by the shift identity of §1.
Entries of v have degree at most three. Consequently the degrees
of $v_0,U,\widehat{H[v,v]}$ are at most $3,5,7$. Entries of
$\operatorname{adj}(W)$ have degree at most 30, so C has degree
at most 42. The script interpolates on 48 distinct points with
$v_0\ne0$, verifying these bounds independently. The leading
coefficient of B does not vanish under reduction. Thus coprimality
over the finite field tests invertibility of the four multiplication
maps modulo the monic normalization of B, regardless of degree
drops in the other polynomials. It lifts by the same simple-root
and horizontal-divisor argument as in [the transfer note](FOLD-TRANSFER.md#6-exact-verification).

## 7. Consequence for possible exposure

If a general point on one of these lines is exposed to a genuine
open gap, follow its ordinary fold in either direction. The first
cusp on that side has a preceding interval with a regular competitor.
If there is no such cusp the straight tail itself has regular
competitors. On at least one of the two sides a cusp occurs, since
the quintic is real of odd degree. Thus exposure cannot persist on
the full ordinary arc to either end. Which other solutions are
available **before** those intervals is not decided here.
