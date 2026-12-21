# An A space as the limit of a true seven-product program

Use the real centered monic slice at degree 32. Use letters
$E=\langle 1,X,X^2,X^4\rangle$, $E_+=\langle X,X^2,X^4\rangle$.
For a polynomial $Z$ of degree 44, its normalized high coefficients
in this note mean those of the centered monic polynomial obtained
by translating the input and dividing by the leading coefficient.
Write
$$
       A=\widehat Z_{42},\qquad B=\widehat Z_{41},\qquad
       C=\widehat Z_{39}-AB.                                       \tag{1}
$$

**Theorem.** Fix a general degree-32 target $Y$ **having a real A
realization**, and choose any of its real A spaces $W_6$.
There are true seven-product programs of exact degree 44 for which
$$
             Z\longrightarrow Y,\qquad
             W_7\longrightarrow W_6+\langle X^3\rangle .           \tag{2}
$$
Here $W_j$ is the space spanned by the inputs and the first $j$
products, and limits of spaces are in the real Grassmannian.
One may prescribe the following data independently of $Y$ and its
chosen space, for either sign $\epsilon=\pm1$ and every sufficiently
small $t>0$:
$$
 Z_{44}=\epsilon t^{121},\qquad A=B=0,\qquad
 \widehat Z_{40}=\epsilon t^{-61},\qquad C=t^{-3}.                  \tag{3}
$$
In particular one can take the actual upper target centered, with
coefficients at $44,43,42,41,40,39$ exactly
$(\epsilon t^{121},0,0,0,t^{60},\epsilon t^{118})$.
The remaining upper coefficients are chosen by the construction.
Alternatively one can prescribe **all** rows $0$ through $32$
exactly as in $Y$, retaining (3) in centered coordinates but allowing
a small translation of the actual upper polynomial.
In both cases the output coefficients are real analytic at $t=0$.
The program weights may have poles. Section 7 gives a third
version retaining all lower coefficients **and** exact centering
without translation, at the cost of allowing the normalized rows
42 and 39 to vary. See [the comparison theorem](OPPOSITE-LIFTS.md)
for a second inverse of the very same upper target.

There is also a finite version. For any fixed real $A,B$ and
either sufficiently large positive or sufficiently large negative
**constant** $C$, one can have $Z\to Y$ and a limit containing
$W_6$, with (1) fixed. Here the threshold may depend on the
chosen realization. It can be taken uniform on compact sets of
realizations satisfying the open guards below. The extra limiting
direction in this version need not be $X^3$.

Thus the [restriction for C](DESCENT-44-C.md) based solely on the
rationality of the prescribed projective limit cannot hold for A.
We do not claim arbitrary prescriptions work. The
direction of this theorem is from a given lower real space to a
suitable upper branch. It does not assert that an independently
specified completion of the upper target has such a branch, or that
one can extract the lower realization from an arbitrary upper inverse.

## 1. The lower space and two octics

Write a lower realization in the usual A normalization as
$$
 \begin{gathered}
 V_l=E+\langle H,T\rangle,\qquad T=HL,\qquad
 L=X^4+dX^2+eX,\quad J=X^4+d'X^2+e'X,\\
 P=(T+U)J,\quad U\in\langle H,E\rangle,\qquad
 W_6=V_l+\langle P,Y\rangle,\\
 Y=(P+\mu T+v_1)(P+\nu T+v_2)+\tau_0 T+v_3,\qquad
 v_i\in E+\langle H\rangle .
 \end{gathered}                                                     \tag{4}
$$
$H$ is monic of degree eight, $H_7=0$, with entries $a,b,c$
at $6,5,3$. The fifth product has degree 16.
Absorb a readout on $P$ into a factor, correcting the old readout.
Put
$$
        r=d+d'-a,\qquad s=e+e'-b,\qquad k_0=de'+ed'-c,\qquad
        p=(2d-a)/r,\quad q=(2e-b)/s .
$$
Use $rs(\mu-\nu)\ne0$ and $p\ne q$. These are nonempty open
conditions on the irreducible square A chart, since the indicated
parameters vary freely. They and regularity hold at every realization
of a general target by the dimension argument and the A regularity
certificate of [J15](../degree32/function-field-abc/J15/README.md).
More explicitly, remove the constant of $H$ by a readout on
$L$ and that of $U$ by a readout on $J$. Opposite changes to
the constants of the final factors can be absorbed into
$\tau_0 T+v_3$, since their difference lies in $V_l$. This gives
the 31 coordinates of [POLAR-LIFT §1](POLAR-LIFT.md). Their
nondegenerate open set agrees with the J15 description: the
three unknown octic corrections in $E_+$ are recovered from
the low rows by multiplication by $L$ as in §3. Multiplication
by $J$ has the same three-coordinate test. Their nonzero
determinants are, up to sign, $\mathrm{res}(H/L)$ and
$\mathrm{res}(H/J)$. The complement is a proper algebraic
subset of the normalized source and cannot dominate.

For a large real number $\sigma$ define
$$
 \begin{aligned}
 k&=k_0-2\sigma(1-\sigma)rs,\qquad D=rX^6+sX^5+kX^3,\\
 R_1&=H+\sigma D,\qquad R_2=H+(1-\sigma)D,\qquad
 V'=E+\langle H,D\rangle .
 \end{aligned}                                                     \tag{5}
$$
Then $W=P-R_1R_2$ has degree at most 12 and $W_{11}=0$.
Indeed the rows $14,13,11$ of $P$ are those of $HLJ$ and
$LJ-H\equiv rX^6+sX^5+k_0X^3\bmod E$. The extra row 11
in $\sigma(1-\sigma)D^2$ is precisely cancelled in (5).

## 2. A real product with the correct lower rows

For every sufficiently large $|\sigma|$ there are $A_4,B_4\in E_+$
such that, with $\lambda=\sigma^8$,
$$
           (R_1+A_4)(R_2+B_4)=P+\lambda T+v,\qquad v\in V'.        \tag{6}
$$
Moreover their coefficients are $O(|\sigma|^9)$, those of $v$
in the basis $E,H,D$ are $O(|\sigma|^{18})$, and all choices are
meromorphic at $1/\sigma=0$ with real values on the real axis.

Here is a direct proof. Write $A_4=\lambda A_*,B_4=\lambda B_*$,
$\eta=1/\lambda$ and put
$$
 F=A_*+B_*,\qquad G=(1-\sigma)A_*+\sigma B_*.
$$
The required condition is
$$
       A_* B_*+\eta[H(F-L)+D G]-\eta^2 W\in V'.                    \tag{7}
$$
Set $G=gX^4+\sigma^2(r x X^2+s y X)$ with two unknowns $x,y$.
Impose the four rows $12,10,9,7$ on the bracket minus $\eta W$.
For $K=F-L$ they give
$$
 \begin{aligned}
 K_4&=\eta W_{12},\qquad K_2=\eta(W_{10}-aW_{12})-gr,\\
 K_1&=\eta(W_9-bW_{12})-gs,\\
 (k-br-as)g&=\eta\big(W_7-cW_{12}-b(W_{10}-aW_{12})
                         -a(W_9-bW_{12})\big)-\sigma^2rs(x+y).
 \end{aligned}
$$
These formulas use $H_7=0$ and are unaffected by its free entries.
The remaining projection of a polynomial $M$ in (7) is
$$
  \pi(M)=
  \binom{M_6-aM_8}{M_5-bM_8}
       -\frac{M_3-cM_8}{k}\binom{r}{s}.
$$
The high rows already imposed make this projection zero exactly
for membership in $V'$. Use
$$
           A_*B_*=
 \frac{\sigma(\sigma-1)F^2+FG-G^2}{(1-2\sigma)^2}.
$$
As $1/\sigma\to0$ the equations from $\pi$ extend real analytically.
In fact $W=O(|\sigma|^6)$, $g\to-(x+y)/2$, and the terms with
$\eta$ in (7) have vanishing projection. The terms with $G^2$
of order $\sigma^2$ after division in the product contribute
through the cubic row because $k/\sigma^2\to2rs$.
Multiplying the two components by $4/r,4/s$ gives in the limit
$$
       p+2x+y+x^2+2xy=0,\qquad q+x+2y+y^2+2xy=0.                  \tag{8}
$$
For $w=1+x+y$ their difference and sum reduce to
$$
       w(x-y)=q-p,\qquad
       3w^4+(2p+2q-3)w^2-(q-p)^2=0.
$$
The quadratic in $w^2$ has one simple positive root. Both resulting
nonzero real $w$ give regular solutions of (8), since the first
equation solves for $x-y$ and the scalar root is simple.
The real analytic implicit function theorem now proves (6), with
analytic dependence on the lower parameters locally. The stated
bounds follow from $F=O(1)$, $G=O(|\sigma|^2)$ and
$A_*=(G-\sigma F)/(1-2\sigma)$, $B_*=F-A_*$. For $v$, use
row 8 and then row 6 to extract its coefficients on $H,D$.
Both $H$ and $D$ have zero free entries except those of $H$, which
are fixed.

## 3. Building the actual upper prefix

Write $a',b',c'$ for the entries $6,5,3$ of $R_1$ and put
$$
 d'_*=(A-4a')/3,\quad e'_*=(B-4b')/3,\quad
 k'_* = c'+a'e'_*+b'd'_* .
$$
To impose the last entry of (1), require
$$
                 C=4(c'-a'b')-3d'_*e'_* .                         \tag{9}
$$
This is a cubic in $\sigma$ with leading coefficient $8rs$.
For fixed $A,B$ and either sign of large $C$ it has a simple real
root with $|\sigma|$ large. Also
$h'=c'-a'e'_* -b'd'_*+2d'_*e'_*\sim2rs\sigma^3$ is nonzero.

For any nonzero small $\delta$, let
$$
 D_\delta=D+\delta\big(X^{12}+(a'+d'_*)X^{10}
                    +(b'+e'_*)X^9+k'_*X^7\big),\qquad
 V_\delta=E+\langle R_1,D_\delta\rangle .
$$
This is an actual four-product prefix. To check it, choose
$H'=R_1+Q$ with $Q\in E_+$ and $L'=X^4+d'_*X^2+e'_*X$.
The rows $12,10,9,7$ of $H'L'$ already agree with
$D_\delta/\delta$. The map $Q\mapsto QL'$ modulo
$E+\langle R_1\rangle$ on the space of degree at most eight with
zero seventh row is an isomorphism. Indeed its kernel would require
$QL'=a_0 R_1+E_0$ with $E_0\in E$, and taking the residue after
division by $L'$ gives $a_0 h'=0$. Hence $Q=0$, and both dimensions
are three. This supplies the remaining rows. The real construction
of the octic and product in CUBIC-LINE applies after removing any
constant from $H'$. In particular no $X^3$ readout has been assumed.

Put $H_\delta=R_1-\sigma D_\delta$, which tends to $H$.
Use two genuine next products, with real scalars $\beta$ and
$\alpha=(\mu-\lambda)\sigma\beta/(1-2\sigma)$:
$$
 \begin{aligned}
 Q_1&=(R_1+A_4+\alpha D_\delta)
                 (R_1+(1-2\sigma)D_\delta+B_4),\\
 Q_2&=H_\delta(L+\beta D_\delta).
 \end{aligned}                                                     \tag{10}
$$
For $u\in V'$ let $[u]_\delta$ substitute $H_\delta,D_\delta$
for $H,D$ in the basis $E,H,D$. Define
$$
 \begin{aligned}
 B_i^*&=Q_1+(\mu_i-\lambda)Q_2+[v_i-v]_\delta,
                    \qquad (\mu_1,\mu_2)=(\mu,\nu),\\
 Z_*&=B_1^* B_2^*+\tau_0Q_2+[v_3]_\delta .
 \end{aligned}                                                     \tag{11}
$$
By (6) and (10), for fixed large $|\sigma|$ these tend to the
operands and target of (4) as $\delta,\beta\to0$.
The $D_\delta^2$ coefficient of $B_1^*$ vanishes identically,
and the exact heads are
$$
 [B_1^*]_{20}=\delta(1-2\sigma+\alpha+(\mu-\lambda)\beta),
 \qquad [B_2^*]_{24}=\delta^2\sigma\beta(\mu-\nu).
$$
They are both nonzero for small nonzero $\delta,\beta$.
Thus the output has degree 44. Its normalized logarithmic
drops 2, 3, 5 are those of $(H')^4(L')^3$, since the factors
have the respective heads $D_\delta R_1$ and $D_\delta^2$,
up to scaling and corrections starting at drop four with vanishing
drop five. This verifies (1) and (9) exactly.

For fixed $\sigma$ the space after seven products contains
$E,H_\delta,D_\delta,Q_2,B_1^*,Z_*$. Their limits span
$W_6+\langle D\rangle$ and are independent by degrees, proving
the finite assertion. All uses of large or small parameters above
are uniform locally in the guarded lower data, hence on compact
subsets by finite subcovers.

## 4. A universal prescription for the six highest rows

Take $A=B=0,C=t^{-3}$ in (9). Write $u=t\sigma$. After multiplying
by $t^3$, equation (9) at zero becomes $8rsu^3=1$, so $u$
has an analytic real branch with $u(0)\ne0$. All formulas in the
preceding sections are meromorphic in $t$ and real for real $t$.
Use two additional scalar parameters $d_0,\omega$, bounded locally
with $d_0$ near one, and put
$$
        \delta=t^{30}d_0/(1-2\sigma),\qquad \beta=t^{30}\omega.
$$
The following estimates refer to coefficients of whole polynomials
and hold locally uniformly in the lower data:
$$
 \begin{array}{ll}
  D=O(t^{-2}),& D_\delta-D=O(t^{28}),\\
  H_\delta-H=O(t^{27}),& \alpha=O(t^{22}),\\
  Q_2-T=O(t^{27}),& [v]_\delta-v=O(t^9),\\
  Q_1-(P+\lambda T+v)=O(t^{11}).&
 \end{array}
$$
For the last bound, the two perturbations of the factors in (6)
are $O(t^{20})$ and $O(t^{27})$, respectively, while the factors
are $O(t^{-9})$. Also $\lambda=O(t^{-8})$, so (11) gives
$B_i^*=P+\mu_i T+v_i+O(t^9)$ and $Z_*=Y+O(t^9)$. These functions
therefore extend analytically through zero, including in the local
lower data and $d_0,\omega$. In the space limit use
$D_\delta/k\to X^3$ in place of $D_\delta$ to prove (2).

The two exact leading terms of Section 3 give
$$
 \left.\frac{[Z_*]_{44}}{t^{121}}\right|_{t=0}
   =\frac{d_0^3\omega(\mu-\nu)}{4u(0)},\qquad
 \left.\frac{[Z_*]_{40}}{t^{60}}\right|_{t=0}=d_0^2.
$$
For the second identity the degree-20 entries of both factors
are $t^{30}(d_0+o(1))$. The extra contribution in $B_2^*$ from
$D_\delta^2$ at this row is $O(t^{89})$, using
$[D_\delta]_8=0$. Its rows $21$ through $24$ are
$O(t^{89})$ by the same leading coefficient and the two head
drops of $D_\delta$. All rows of $B_1^*$ stay bounded.
Thus these two rescaled coefficients are real analytic.
At $t=0$, $d_0=1$ and $\omega=4\epsilon u(0)/(\mu-\nu)$
give the desired leading coefficients with invertible differential
in $d_0,\omega$. The implicit function theorem sets them exactly
for all small $t$. This proves the centered version of (3).
In particular the choices of the three normalized heads, the
degree-40 coefficient and the leading coefficient in this
construction use no information from the lower realization.


The next two coefficient bounds, useful for a second
normalization, are
$$
                [Z_*]_{38},[Z_*]_{37}=O(t^{59}).                   \tag{12}
$$
Indeed above row 16 each factor in (11) has contributions only
from $(1-2\sigma)D_\delta R_1$ and $D_\delta^2$. The coefficients of the
first of these products are $O(t^{30})$ at row 20, zero at 19,
and $O(t^{29})$ at 18 and 17 since the normalized drops 2 and 3
are $O(t^{-1})$. Its multipliers in (11) stay bounded.
The second has zero multiplier in $B_1^*$ and multiplier
$\sigma\beta(\mu-\nu)=O(t^{29})$ in $B_2^*$.
After multiplication this contributes $O(t^{88})$ at 19 and
$O(t^{60})$ at 18 and 17, using the rows $12+6$ and $12+5$
in the square. For (12) combine the two factor estimates with
the bounds on rows 21 through 24 above. Row 39 of $Z_*$
is already fixed at $\epsilon t^{118}$.

In particular set $L=t^{-61/4}$ and divide $Z_*(LX)$ by
$[Z_*]_{44}L^{44}$. The resulting monic polynomial tends to
$X^{44}+\epsilon X^{40}$. For rows 38 and 37 the required
bounds before normalization are respectively $o(t^{59/2})$
and $o(t^{57/4})$, both supplied by (12). All rows up to 36
are bounded and acquire positive powers of $t$ after normalization.

## 5. Prescribing the entire lower target exactly

Use the local real analytic inverse through the given regular A
realization to let the centered lower target $Y'$ vary near $Y$.
To (11) apply an outer scaling $m$ near one and an input translation
$b_*$ near zero, setting
$$
                    Z(X)=m Z_*(X+b_*).
$$
Set the two high equations on $mZ_*$ **before** translation as in
Section 4. Taking the centered representative of $Z$ undoes the
translation, so these equations imply (3). The other 33 equations
are the rows $0,1,\ldots,32$ of $Z$, prescribed by $Y$.
At $t=0$ these rows are those of $mY'(X+b_*)$. Their differential
in $Y',m,b_*$ is invertible, since the scalar controls degree 32
and translation controls degree 31 with derivative 32.
They are independent of $d_0,\omega$ at zero. Together with
the two high equations this gives an invertible block triangular
differential, proving the claim by the implicit function theorem.
The upper spaces still have the limit (2) since $b_*\to0$ and
the lower program tends to the specified one. Estimate (12) and the normalization limit also persist after bounded input translation and output scalings tending to one, by expansion from higher rows.

The orders above are a convenient sufficient choice. They make
no assertion of minimum growth. In particular this is an
existence theorem for completions with a selected real limit,
not a proof that any real inverse of any completion must return
that limit.

## 6. Regular upper programs and special lower programs

In the centered version of (3), **without fixing the lower
coefficients for each nonzero parameter**, the upper programs can
also be required to be regular in the full centered seven-product
chart. This preserves (2), (3), (12) and the normalization limit.

Indeed both products in (10) have degree 24 and after making
them monic their difference has degree 20 by (11). They therefore
give the polar chart (2)-(3) of CUBIC-LINE. Explicitly normalize
each input to be monic and remove constants by old corrections.
The half-sum of the two products and their difference divided by
the difference in row 20 give the two monic directions. The
difference of row 20 divided by four is the signed spacing, whose
square is $\kappa>0$. Half-sums and scaled differences of the
operand means and half-differences give the four lower lists in
that chart. Absorb any final readout of the two directions into
the constants of the final factors and correct the old readout.
All these choices are meromorphic in $t$.

Use $z=1/t$. In the centered monic chart solve successively for
$L_2,L_1,H_3$ and the scalar $b$ multiplying the degree-20 direction
in the degree-24 final factor, using the normalized rows
$42,41,39,40$ set to $0,0,z^3,\epsilon z^{61}$, respectively.
The first three use the linear head identities and the last has
coefficient one on $b$. This leaves an affine parameter list, and
the original full Jacobian determinant after substitution is a
polynomial in this list and $z$. At $z=0$ it is nonzero at the
certified point over $X^{44}+X^3$ in CUBIC-LINE. Thus the polynomial
is nonzero over the field of meromorphic germs in $t$.

Add $t^N v$ to the remaining free list, with $v$ a constant real
vector, solving again for the four eliminated entries. For every
$N$ this substitution into the determinant is invertible as a
change of polynomial variables over the germ field. Choose $v$
so the resulting germ is nonzero. The determinant is then nonzero
for every sufficiently small positive $t$. Take $N$ sufficiently
large beforehand to keep $\kappa>0$ and preserve the stated
limits and estimates. This is possible since the original data
are meromorphic and all the coefficient and space calculations
involve only finitely many polynomial or rational operations,
using a nonzero minor for the space coordinates. Output scaling
restores the prescribed leading coefficient.

For **any** real A program (4), even at a special target or
outside the open guards, one still obtains the centered version
of (2)-(3) with regular upper programs and the same normalization
limit. Approximate its A parameters by general real ones. The
lower spaces converge because the monic pivots stay distinct,
and adding $X^3$ also preserves independence. For approximant
number $n$ impose errors below $1/n$ in (2) relative to that
approximant and in the normalization limit, for all sufficiently
small $t$. Take successively decreasing thresholds tending to
zero and use that approximant on the corresponding interval.
This last diagonal argument need not give analytic dependence
at zero or exact agreement in the low rows for positive $t$.

## 7. Exact lower block and simultaneous centering without translation

There is a useful alternative when row 31 of the actual upper
polynomial must be kept zero together with row 43. Keep any
general lower realization as in (4). There are analytic centered
$Z\to Y$ with
$$
 \begin{gathered}
        Z_{0..32}=Y_{0..32},\qquad
        Z_{44}=\epsilon t^{121},\quad Z_{41}=0,\quad Z_{40}=t^{60},\\
        W_7\longrightarrow W_6+\langle X^3\rangle,\qquad
        Z(LX)/(Z_{44}L^{44})\longrightarrow X^{44}+\epsilon X^{40},
                       \qquad L=t^{-61/4}.
 \end{gathered}                                                    \tag{13}
$$
Here the scalar $L$ is used only in the final input rescaling.
We let $A,C$ vary instead of changing the input by translation.

Use $\sigma=1/t$, $A=A_0 t^{-2}$, $B=0$, defining $C$ by (9).
Use $\delta,\beta$ of §4, and vary $A_0$ near $-6r$.
Then $t^3h'\to s(2r-11A_0/9)$, equal to $28rs/3$ at the
proposed point. In particular the prefix construction still
applies. The estimates on whole polynomials in §4 are unchanged:
$a'+d'_* =O(t^{-2})$, $b'+e'_*=O(t^{-1})$ and $k'_*=O(t^{-3})$,
while $\delta=O(t^{31})$.

In either $B_i^*$ the term proportional to $D_\delta R_1$
has row 20 equal to $t^{30}(d_0+o(1))$. The ratio of its row
15 to row 20 is
$$
 c'+a'(b'+e'_*)+b'(a'+d'_*)+k'_*
       = 2c'+\tfrac23(a'B+b'A)-\tfrac{10}3a'b' .
$$
Its leading term at weight three is $4rs+2s A_0/3$.
The rows 18 and 17 in this product with its multiplier are
$O(t^{28}),O(t^{29})$, respectively. The multiplied $D_\delta^2$
in $B_2^*$ adds $O(t^{58})$ to row 15 and $O(t^{87})$ to
row 20, and its rows 21 to 24 are $O(t^{89})$ or smaller.
Indeed its multiplier is $O(t^{29})$, and the coefficients of
$D_\delta$ at $12,10,9,7$ are $O(t^{31}), O(t^{29}), O(t^{30}),
O(t^{28})$, respectively. The products of $D_\delta$ with
$E$ have zero row 15. Both final factors tend to monic
degree-16 polynomials. Consequently only rows 15 times 16
contribute to the limit
$$
                  Z_{*,31}/t^{27}\longrightarrow
                            2d_0(4rs+2s A_0/3).
$$
This has derivative $4d_0s/3\ne0$ in $A_0$ and vanishes at
$A_0=-6r$. In the rescaled rows 40 and 44 the limits from §4
hold with $u(0)=1$. The rows 38 and 37 are $O(t^{58})$ and
$O(t^{59})$ respectively. Row 39 is $O(t^{118})$ by (9).

Vary $Y'$ and the overall multiplier as in §5, now with $b_*=0$.
The 32 lower slots $0,\ldots,30,32$ give the invertible block
in $Y'$ and the multiplier. Use $d_0,\omega,A_0$ for the three
rescaled equations at $40,44,31$ with values $1,\epsilon,0$.
At zero the first two of these equations are independent of
$A_0$ and invertible in $d_0,\omega$. All these system entries
are analytic by the estimates above. The implicit function theorem
therefore proves (13), including the space limit as in §4.
The growth estimates give the stated rescaling limit, since the
additional normalized row 42 is only $O(t^{-2})$ before dilation.
This version does not require a regularity assertion for the
upper branch.

[Symbolic checks](ascent_44_a.py) and
[local replay](ascent44-replay.txt).
