# Two simultaneous real marks over the scalar residue locus

This uses [RESIDUE-SCALAR](RESIDUE-SCALAR.md), [FIFTH-MARK](FIFTH-MARK.md) and the real products of
[CUBIC-LINE](CUBIC-LINE.md). Throughout $N$ is monic centered of degree 56,
$Z=\pi_DN$ is the **unmodified** monic centered quotient of degree 44,
and $R=\rho_DN$. Use the same $H,L,T=HL,V,h$ as in RESIDUE-SCALAR,
$V_8=E+\mathbb RH$, and $D\in T+V_8$. Assume $h\ne0$ and
$$
  [Z]=4[H]+3[L],\qquad [N]=5[H]+4[L],\qquad
                       \operatorname{res}(R/H)=0.                 \tag{1}
$$
For each $D$ satisfying the two divisor constraints of RESIDUE-SCALAR
§1 its $V$ is prescribed. The data $(N,D)$ on (1) have independent
coordinates $H,L$, the five coefficients of $D-T$, the 40 entries of
$Z$ outside its three prescribed logarithmic drops, and 11 entries of
$R$. In particular they form one irreducible rational family.

**Theorem.** For every general real $(N,D)$ on (1) there are genuine
seven-product programs with the prescribed four-product space, two
actual parallel products $P,P'$ at distinct positions, and output $Y$
such that
$$
 \begin{gathered}
    \rho_D N\in\rho_D W,\qquad W=V+\langle P,P'\rangle,\\
    Z-Y\in\mathcal T=\langle
       X^{17},X^{16},X^{15},X^{14},X^{13},X^{11},
                       X^{10},X^9,X^7,X^6,X^5,X^3\rangle .
 \end{gathered}                                                    \tag{2}
$$
Hence **the same program** followed by a single genuine product
supplies $N-D(Z-Y)$. All remainder coefficients are exact. No sixth
product is duplicated. The conclusion applies at a general point of
every open divisor region in (1), including the three ends of
RESIDUE-SCALAR. At the earlier stage of matching $Z$ through degree
27, none of the entries of $Z$ at 26 and below are needed. All nine
entries $26,\ldots,18$ and the six pivot readout entries can subsequently
be prescribed arbitrarily, with no restriction on their size.

For every general $N$ the solution family in (2) has open real
pieces of dimension twelve, nine for $D$ on (1) and three more.
On an open dense subset of these pieces the map to the twelve
coefficients of $Z-Y$ is a local diffeomorphism. These assertions
allow the two products and the quotient to vary together with $D$.
They do not imply that the defect zero is reached for every $N$.

## 1. Two uses of the six low product coordinates

Write $k=(u-2d,v-2e)$ and $l=(v-2e,u-2d)$. For pairs use
$J(x,y)=x_1y_2+x_2y_1$ and $x\cdot X=x_1 X^2+x_2X$ in expressions
for operands. Use the ordered list
$$
       \mathcal B=(H^2,HX^2,HX,LX^2,LX,X^3)
$$
modulo $V$. It is a basis of $V_8^2/V$. It also identifies this
space with $\rho_D(V^2)/\rho_D V$, by the dimensions and leading
pivots in RESIDUE-SCALAR. In the latter identification one must first
reduce the six basis vectors modulo $D$. Pull $R$ back to this
six-space and write its coordinates as $(R_a,R_b,R_c,R_g)$ in
blocks of sizes $1,2,2,1$. They are freely variable, independently
of the five old residue coordinates.

Use
$$
   A=H+aL+i\cdot X,\qquad B=b_H H+b_L L+i'\cdot X .
$$
The coordinates of $AB$ are
$$
  (b_H,\ i'+b_H i,\ a i'+b_L i-a b_L k,\ J(i,i')-h a b_L).       \tag{3}
$$
This follows by $L^2\equiv -k_1 LX^2-k_2 LX-hX^3$ modulo $V$.
Denote the corresponding homogeneous square map on the four
coordinates $(H,L,X^2,X)$ by $q$. The symbols $i,i'$ denote
two-vectors throughout.

Let $s$ tend to either infinity and set
$$
                     P=(D+sA)(D+B/s).
$$
The product has residue represented by $AB$ independently of $s$.
For a scalar $b$ write $C$ for the monic Laurent solution of
$C(P+bC)=Z$, and $G=[C]_+$. The calculations of FIFTH-MARK §2
give $G\in V^2$ precisely when
$$
  f(b)=\operatorname{res}\frac{Z}{HP}
    -b\operatorname{res}\frac{Z^2}{HP^3}+2h b^2=0.               \tag{4}
$$
All quantities in the proof of (2) through row 27 may be evaluated
using just $Z_{\ge27}$. Using the whole $Z$ in the Laurent notation
causes no change to the needed classes.

## 2. A regular quadratic root and the leading low three entries

Put
$$
   E_*=\frac Z{D^3},\qquad
   \theta=\frac{\operatorname{res} E_*}{h}.
$$
There is a root $b=-s+\beta$ of (4) with $\beta$ analytic at
$s^{-1}=0$, tending to $\theta$. Indeed in the first residue of
(4) the terms of orders two and one in $s$ are
$$
    h s^2-s\operatorname{res}\frac{Z A}{H D^3}.
$$
In the second they are, at orders one and zero,
$-3hs+\operatorname{res}(Z^2/(HD^6))$. Expand the reciprocal of
$(1+sA/D)(1+B/(sD))$. The degree-four series supplying these
leading coefficients all have the three drops of $H/L$. Terms
at degree zero have no next coefficient. After substitution the
quadratic terms cancel, and the coefficient of $s$ in $f(-s+\beta)$
is
$$
             \operatorname{res}\frac{E_*(E_*-A)}H-h\beta
                         =\operatorname{res} E_*-h\beta .
$$
Here $[E_*]=[H]=[A]$ so $(E_*-H)(E_*-A)/H$ is of degree at most
zero with no residue. Divide by $s$ and apply the implicit function
theorem, since $h\ne0$.

Write $[E_*]_+-H$ in the basis $(L,X^2,X,1)$, and let $m$ be its
two middle coordinates **minus** $\theta k$. Define
$$
              z=m-i,\qquad n=(z,l\cdot z)\in\mathbb R^3 .
$$
Expand
$$
        G=D S+[\gamma]_{\mathcal B}\pmod V,\qquad
                 S\in H+\langle L,X^2,X\rangle .
$$
The basis of $V^2$ used in [PENCIL-44](PENCIL-44.md) is unchanged by using $D$ in
place of $T$ in its cross terms. Then
$$
    S=O(1),\qquad
    s^{-2}\gamma\longrightarrow (0,0,0,n_1,n_2,n_3).             \tag{5}
$$
Both expressions are analytic in $1/s$ through zero, also in all
bounded shape parameters on sufficiently small neighborhoods.

Here are details retaining the low normalization. Write $C=DA+K$.
The three logarithmic drops agree at $C,DA$, hence $K$ has degree
at most sixteen with no fifteenth row. Direct substitution gives
$$
\begin{aligned}
 U&=E_*-A-\beta A^2/D,\\
 K_0&=DU-A^2B/D-AB/s,\\
 J_1&=(s-2\beta)A/D-AB/D^2-B/(sD),\\
 K&=K_0+J_1K+(s-\beta)K^2/D^2 .                                \tag{6}
\end{aligned}
$$
In the degree bounds that follow a series capped at degree $a$
also has coefficient zero at $a-1$. Products add the caps.
The caps of $K_0,J_1,(s-\beta)/D^2$ are $16,-4,-24$.
Write $K_1=J_1K_0+(s-\beta)K_0^2/D^2$, capped at 12.
Successive substitution modulo terms capped at four gives
$$
                     K=K_0+K_1+J_1K_1 .
$$
Indeed the next mixed term $(s-\beta)K_0K_1/D^2$ is already
capped at four. The polynomial parts of all terms capped at four
belong to $E$. This also proves $S$ bounded, since $K_1$ has no
eleventh row and the terms below it cannot change the high cross
coefficients. More precisely, after removing $DH$ the rows $16,14,13,11$ recover the three remaining cross coefficients and the coefficient at $H^2$. Reduce $H^2$ by $D$ times a centered quartic. The pivot at 11 is $h\ne0$. None of $K_1$ or the lower terms can affect these four rows. In $s^{-2}K$ only $s^{-2}J_1^2K_0$ survives modulo
$V$ in the limit. The contribution from $-A^2B/D$ there is capped
at four. Thus the required low limit is the polynomial part of
$$
            (A^2/D)\,(E_*-A-\theta A^2/D).
$$
The first series is $L+k\cdot X+\text{constant}+hX^{-1}+O(X^{-2})$.
The second is $gL+z\cdot X+\text{constant}+O(X^{-2})$ for some $g$.
In particular the second residue is zero, using the definition of
$\theta$. In the product the $gL^2$, $g(k\cdot X)L$, $ghX^3$ terms
cancel modulo $V$ by (3). The remaining class is precisely
$(0,0,0,n_1,n_2,n_3)$, proving (5).

## 3. The second mark and all residue coordinates together

Fix a real number $\lambda\ne0$, the coefficient on $P$ in the
readout using $P,G$. Write $(R_a,R_b,R_c,R_g)/\lambda=(A_0,B_0,C_0,G_0)$.
Fix also a nonzero real $r$, avoiding
$$
                (1+r)\{h(1+r)-r\,l\cdot k\}=0 .
$$
For a variable $c$ take the trial position
$\ell=-r(c-a)$. The second genuine product test at this position
is the square equation
$$
 q(A')=q(A+B/s^2+\ell S/s)
           -4\big(\operatorname{coord}(AB)+\ell\gamma\big)/s^2,
                 \qquad A'_L=2c-a .                             \tag{7}
$$
Here $\operatorname{coord}$ means the six coordinates in (3).
Indeed the second operands are
$$
        D+(sA+B/s+\ell S\ \pm sA')/2 .
$$
Their product is $P+\ell G$ modulo $V$. For the first three
coordinates on the right of (7), the leading entry tends to one,
so the $H$ coordinate of $A'$ is uniquely recovered near $+1$,
and then the two entries at $X^2,X$ by linear division. These
entries tend respectively to $1$ and $i$. This is an actual real
analytic square test through the limit.

For the readout impose all six equations
$$
       (A_0,B_0,C_0,G_0)=
                 \operatorname{coord}(AB)+\omega\gamma/s^2 .      \tag{8}
$$
Because $D S$ disappears modulo $D$, this gives the exact remainder
of $\lambda P+\lambda\omega G/s^2$ up to the five old directions.
Those are supplied independently by $V_8$.

Take $s^{-1}=0$. Using (5), the last three equations of (7) become
$$
         4(c-a)(i-ck,-hc)=-4\ell n.
$$
Seek $c-a\ne0$. After division the system is linear. Indeed
$$
       i-ck=r(m-i),\qquad -hc=r\,l\cdot(m-i).
$$
It has an invertible derivative in $i,c$ and gives
$$
        c=\frac{-r\,l\cdot m}{h(1+r)-r\,l\cdot k},\qquad
                         i=\frac{ck+r m}{1+r}.                    \tag{9}
$$
In particular $r n=(i-ck,-hc)$. The high three rows of (8)
give $b_H=A_0,\ i'=B_0-b_H i$. The remaining three rows are
$$
 (C_0,G_0-J(i,i'))=
               a(i',0)+(c-a)b_L(k,h)+(rb_L+\omega)n.             \tag{10}
$$
The columns $(i',0),(k,h),n$ are independent precisely when $i'$
and $i$ are independent, since $rn=(i,0)-c(k,h)$.
They first recover the three displayed scalar multipliers linearly.
Require the resulting $a\ne c$, so that $b_L,\omega$ are then
uniquely recovered. All these conditions are general. For fixed
$H,L,D$, the two entries of $m$ are free by varying the corresponding
sixth and seventh drops of $Z$, while $\theta$ uses the ninth
drop, independently adjustable. Thus $i\ne0$ is available. The
six coordinates of the prescribed residue are free, so $i'$ may
be independent of $i$, and the last three coordinates then give
arbitrary $a$. If desired one may also require $\omega\ne0$.
More precisely the qualifications hold for every general data point
and general values of the two additional constants $r,\lambda$,
by clearing denominators and comparing coefficients.

The limit derivative is invertible in the nine variables
$i,c,b_H,i',a,b_L,\omega$. This follows from the three consecutive
solves, dividing (7)'s last three equations by $4(c-a)$ in the
chosen neighborhood. All equations are analytic through $1/s=0$.
The implicit function theorem proves the exact assertions for every
sufficiently large $|s|$, with two real distinct product positions.
The square equations give a true second product $P'$ as in (7),
so $G$ is available by readout. The Laurent identity for $C$ gives
$(P+bG)G=Z$ through row 27 after a possible change of the three old
coefficients of $G$ at $T,H,L$. In fact with $G=[C]_+$ the error
already has degree at most 23, since $C-G$ has degree at most $-1$.
The argument uses no assumption on the reality of the other
quadratic root.

## 4. Why the remaining linear matrix is generically invertible

This paragraph verifies that the preceding open families do not
all lie on an exceptional locus of FIFTH-MARK. One can count
independent ordinary coordinates without knowing any inverse count.

Temporarily retain only the high rows $42,\ldots,27$ of $Z$.
Consider the following ordinary data.
$$
 \begin{array}{c|r}
 H,L,D & 13\\
 \text{two ordered products with four nonconstant shifts per operand}
        &16\\
 b &1\\
 \text{three coefficients at }T,H,L &3\\
 \text{two mark and five old residue readouts} &7
 \end{array}                                                      \tag{11}
$$
The product factors have leading $D$ and no additional constant.
Their shifts are in $\langle H,L,X^2,X\rangle$.
Their position difference $\ell=[P'-P]_{20}$ is nonzero.
Put $G_0=(P'-P)/\ell$ in this paragraph only, and add the three
displayed shifts to make $G_c$. The prescribed high $Z$ is read
as $(P+bG_c)G_c$ through row 27. The residue uses the basis
$P,G_0,V_8$ modulo $D$, with the coefficient of $P$ denoted by
$\lambda$. No independence of these last seven projected columns
is required to record their coefficients.

The 40-dimensional data (11) contain a nonempty real open set of
the constructed solutions. Indeed the parameters we used are
$H,L,D$ (13), the compatible high $Z$ (13), $R$ (11), and
$s,r,\lambda$ (3). All forty are recovered smoothly from (11)
on the specified branch. The first 37 are the given polynomials
and the two indicated outputs. Read $s$ as the $H$ coefficient
of the first operand shift, $a$ after division by $s$. The oriented
difference of the second operands divided by $s$ gives $A'$,
so recover $c=(A'_L+a)/2$ and $r=-\ell/(c-a)$. Finally read
$\lambda$ directly. In mapping to (11), take the three coefficients
of $G-G_0\in V$ and discard the remaining quadratic. This does
not change the high $Z$, since its product with a degree-24 factor
has degree at most 26. For the residue, absorb the old correction
from $G-G_0$ into the five old coordinates. The triangular solve
for these old entries is unique. This proves the local openness
at every ordinary point of the construction.

The six-by-six matrix of FIFTH-MARK §3 has entries
$$
       M_{i,Q}=[X^{-i}]\frac{C Q}{P+2bC},
               \qquad i=1,\ldots,6,\quad Q=T,H,L,X^2,X,1.
$$
Its entries are rational in (11), since only the high $Z$ is
needed. It is generically invertible there. To check the last
claim one may use the witness of FIFTH-MARK §4 at its true root.
Any true pair in that chart gives the data in (11) by choosing
$D$ arbitrarily in $T+V_8$, removing operand constants into old
readouts, and taking the three shifts from the recovered Laurent
class. The determinant is unchanged by shifting the first
representative by $V$. Indeed for a variation $\delta P\in V$,
$$
     \delta\frac C{P+2bC}=\frac{-2Z\,\delta P}{(P+2bC)^3}.
$$
The right side has order at most $-16$, so only the $T$ column of
$M$ can change. Through exponents $-4,-5,-6$ that change is
$-2[\delta P]_{12}$ times the constant column, by the drops of
$Z,T,P$ giving $-[L]$ for both leading series. The other entries
of this column are unchanged. This proves the determinant claim
without any restriction on the old shifts in the witness.

It follows that the constructed solutions with singular $M$ have
dimension at most 39 in the 40 parameters. For clarity, all solutions
above can be taken semialgebraic, by local uniqueness of simple
roots and the implicit solves. Equivalently use all solutions of the
displayed equations with the nonzero local determinants and guards.
The reconstruction from (11) is finite on those ordered data and
the ordinary parameterizations are local diffeomorphisms. Thus for
every general fixed 37-dimensional data set, the bad locus has
dimension at most two in $(s,r,\lambda)$. For general $r,\lambda$
it removes at most finitely many $s$. This also follows by the
semialgebraic fiber dimension theorem. At every remaining point
FIFTH-MARK §§3,5 supplies the real factors and readouts matching
all nine entries $26,\ldots,18$ and the six pivot entries of $Z$.
Their dependence is polynomial of degree at most two in the nine
entries after projection off the old readout.

## 5. Independent motion in the twelve remaining rows

For clarity record all upper program parameters as ordinary data
$z$ consisting of the seven-product chart for $Y$, the five entries
of $D-T$, and the seven residue readouts in (11). There are 55
parameters. One may use two ordered pairs of operand shifts and
remove their constants into $V$ as before. This is the ordinary open
chart of history 39, up to the triangular change
$$
              N'=D Y+\rho_D w_*=
                      D(Y-\pi_D w_*)+w_* ,
          \qquad w_*\in\langle P,G_0,V_8\rangle .
$$
Indeed $\pi_D w_*\in V$. The chart carries no restriction on
the upper readout coefficients. Its map $z\mapsto N'$ has nonzero
Jacobian generally by CUBIC-LINE. In ordered coordinates the
factors of the last seven-product gate are $P+bG+u,G$ with
$u\in V,G\in G_0+V$, followed by an old readout in $V$.

The map from the 40 inputs of §4 and the fifteen prescribed rows
of §5 of FIFTH-MARK to these 55 coordinates is locally invertible.
In fact one recovers (11) from the two marks, $b$, $D$, the seven
readouts and the high $Y$ by extracting the Laurent polynomial
class through degree 3. The other fifteen entries are read from
the actual $Y$. This is a smooth left inverse on the constructed
branch, hence suffices by equality of dimension.

Now allow the twelve entries of $Z$ in $\mathcal T$ to vary,
and put $U=Z-Y$. The construction of $z$ did not use these
twelve inputs. The change to $(z,U)$ is therefore locally
invertible as well. On this whole open set of 67 variables the
map to $(N,U)$ has the explicit expression
$$
                       (z,U)\longmapsto(N'(z)+D(z)U,U).
$$
Its differential is generically invertible. The determinant in
the ordinary coordinates is rational and nonzero since at
$U=0$ it is the full upper determinant. This last specialization
only tests the rational function, with no assertion that the
constructed branch attains $U=0$ at fixed input.

The map to $N$ alone is dominant and admits full-dimensional
real divisor fibers for every general $N$ by RESIDUE-SCALAR.
More explicitly the space (1) has dimension 64 and for general
$N$ its nine-dimensional divisor fibers contain the real ends
proved there. Every excluded proper algebraic locus of the
64-space has dimension at most eight on a general fiber. Thus
there are open ordinary real pieces with (2) at a general $N$.
The same fiber dimension argument for the 67 variables shows
that the singular locus for $(N,U)$ has dimension at most eleven
in a general twelve-dimensional fiber at $N$. Consequently in
the parameters of the constructed solutions at fixed general $N$
the defect map to $\mathcal T$ has rank twelve on an open dense
subset of the ordinary pieces. This proves the stated independence.

Equivalently the outstanding obstruction concerns a genuine
twelve-dimensional real image, all of whose programs already
have the correct high quotient and the correct entire remainder.
The construction does not imply that zero belongs to this image
or to its closure for each general $N$.

## 6. Independent direct check of the leading limit

A second derivation of (5) does not use the recursion (6). Expand
$C$ with Catalan numbers $\operatorname{Cat}_j$ and for this expansion
treat $\beta$ as constant, substituting its analytic value afterwards.
The term with indices $(j,p,q,e)$, where $p,q$ count the two reciprocal
operand corrections and $e$ the power of $\beta$, is
$$
  \operatorname{Cat}_j
    \binom{-2j-1}p\binom{-2j-1}q\binom je
     (-\beta)^e s^{j-e+p-q}
       \frac{Z^{j+1}A^p B^q}{D^{4j+2+p+q}} .                     \tag{12}
$$
Its Laurent cap is $20-4(j+p+q)$. For $s$ exponent $a\ge2$,
discarding caps at most four leaves just $a+e+2q\le3$.
In particular all $B$ terms vanish in this calculation. For $a=2$,
$e=0$, the three coefficients are $1,-3,2$ in increasing $j$,
giving
$$
          \frac{E_*}{D}(A^2-3AE_*+2E_*^2)
                  =\frac{A^2}{D}(E_*-A)\pmod E
$$
on taking polynomial parts. Indeed $E_*-A$ is capped at four,
so terms containing its square have cap at most four.
For $a=2,e=1$ the three coefficients including $(-1)^e$ are
$-6,20,-15$. All terms are already capped at eight, so one may
replace each $E_*$ by $A$ modulo cap four. The answer is
$-\beta A^4/D^2$ modulo $E$. For $a=3,e=0$ the coefficients are
$-1,6,-10,5$, with sum zero, and the same replacement applies.
There are no more terms. This recovers the entire $s^2$ limit
in §2 with $\beta\to\theta$ and bounds the cross coefficients,
since all $s^1$ terms have cap at most twelve after cancellation
of the leading $s^1$ pair
$E_*(E_*-A)$, and none has an eleventh coefficient.


Run `python -B residue_pair.py` with SymPy. See the [checker](residue_pair.py) and the [local run](residue-pair-replay.txt).
The checker expands the relevant terms of (12), uses ordinary
coefficients in $X$ for the three low entries of (5), verifies
the square change and the readout equations, and checks both
linear determinants. In the printed Catalan output $Z$ denotes
the series called $E_*$ here.

## 7. Direct determinant, and the same cubic coefficient as before

One may bypass the dimension argument for nonsingularity of the
six-by-six linear system. This also locates the exceptional data
before introducing the first mark. Use the following quantities of
the given divisor and quotient.
$$
  \delta=\frac1h\operatorname{res}\frac Z{HD^2},\qquad
  \theta=\frac1h\operatorname{res}\frac Z{D^3},\qquad
  J_2=[X^{-2}]\frac{D^4}Z .
$$
Equivalently $\delta=-g_3(j)/h$, $\theta=g'_3(j)/(3h)$ and
$J_2=[X^{-2}]D^5/N$, for the cubic coefficient of RESIDUE-SCALAR
§2. Indeed one may replace $Z$ by $N/D$ in these formulas by
degree, and $g_3$ is independent of the entire old correction $f+t$.
In particular $\delta\ne0$ automatically at all sufficiently large
$|j|$ in that construction. $J_2$ is nonzero generally because
the sixth descending coefficient of $Z$ enters it with multiplier
$-1$.

Write $a_*=s+B_H/s$ with $B_H=b_H$ the octic coordinate of $B$.
For both roots of (4), direct expansion gives
$$
     \frac{f(b)}h=2b^2+(3a_*-2\theta)b+
                     a_*^2-B_H-\theta a_*+\delta .              \tag{13}
$$
For the first residue in (4) expand
$(1+s A/D)^{-1}(1+B/(sD))^{-1}$ through total order two.
The constant term gives $\delta h$. The residues multiplying
$-s,-1/s$ are $\operatorname{res}(E_*A/H)=\theta h$ and
$\operatorname{res}(E_*B/H)=B_H\theta h$, since $A-H,B-B_HH\in E$
and $E_*-H$ has degree at most four with missing third row.
The quadratic terms have degree-four residue $h$ times the
products of the leading coefficients, giving $h(a_*^2-B_H)$.
The next terms are capped at zero. In the second residue the
constant uses $\operatorname{res}(E_*^2/H)=2h\theta$ and the first
corrections give $-3h a_*$. This proves (13), with no undetermined
asymptotic coefficients.

For the branch used above put $b=-a_*+\theta+q_0$. Then
$$
             2q_0^2-(a_*-2\theta)q_0+\delta-B_H=0,\qquad
                             q_0=O(1/s).
$$
The other quadratic root $\bar b$ is $-a_*/2-q_0$ by the sum
of the roots. The first square coordinate of $P$ is
$p_1=(s-B_H/s)^2=a_*^2-4B_H$. Thus
$$
                    p_1-4\bar b^2
                           =-4(\delta+2\theta q_0+3q_0^2).
$$
In [CATALAN-TAIL](CATALAN-TAIL.md) (1) one has
$J=(P+2bC)/C=P^2/Z+3b+O(X^{-4})$.
In $P^2/Z$ only $D^4/Z$ contributes at $-2$.
Indeed the degree-zero terms are multiples of $A/E_*,B/E_*$,
constant up to order $-4$. Consequently
$$
       \det M=-h^2 J_2(\delta+2\theta q_0+3q_0^2)
                          \longrightarrow h J_2 g_3(j).           \tag{14}
$$
The limit holds also along the varying shapes of §3.
In particular **both** signs of sufficiently large $s$ admit
the exact nine-row completion whenever the guards of §3 and
$J_2 g_3(j)\ne0$ hold. No argument involving general lower program
fibers is needed for this last implication.
