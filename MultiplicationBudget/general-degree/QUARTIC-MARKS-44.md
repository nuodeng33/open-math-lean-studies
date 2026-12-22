# Four shape parameters and a quintic in the seven-product quartic limit

Use (1) and (2) of [QUARTIC-DIRECTIONS-44](QUARTIC-DIRECTIONS-44.md)
over $\mathbb R[t,U]/(U^4)$ with target
$$
      t^{11}+U^3W(t),\qquad W=4t^9+\sum_{i=0}^8 w_i t^i .
$$
We give a reduction on an explicit open part of the real program
space. It led to the [regular solutions](quartic44-replay.txt)
on two full coefficient directions and on the other signed axes.

**Test.** Choose a pure monic quintic $G$ with one scalar
restriction. Form two linear systems of sizes five and twelve.
Two scalar equalities then have to hold. At most five distinct
positions remain, selected by a single quintic. Each is checked
for a positive real discriminant and one final scalar equality.
Two accepted positions give a seven-product solution. Conversely,
on the open part stated below, all solutions arise this way.
The four continuous coordinates specify $G$.
A simple real solution with the strict guards lifts as in the
preceding paper.

At the same fixed $G$, the number of positions with positive
discriminant **before the last equality** can attain every
integer from zero to five. The two highlighted stages of this
test must remain separate. We have not shown that a shape with
two accepted positions exists for general $W$.

## 1. The two lower layers

For pure parts write
$$
 G=t^5+a t^4+b t^3+c t^2+d t+e,\qquad t^{11}=FG+R,\quad\deg R<5 .
$$
Require $R_4=0$ and put $r=R_3,\ s_0=R_2$.
Here and below subscripts on $R$ denote ordinary $t$ coefficients.
The pure scalar $a$ agrees with the parameter of (2) in the
preceding paper since $[t^5]F=-a$. The relation $R_4=0$ has
coefficient $2b-3a^2$ on $e$, by the reciprocal series for $G$.
Require $2b-3a^2\ne0$ for the four-coordinate convention.

Write $h_0=-1/3$ and suppose $k\ne0$. The first-layer leading
row in (2) gives $3h+k=0$. The second gives $3i+n=0$.
Use $j,j'$ now for the two normalized lower entries of the twelve
and write $\alpha=k^3,\ \lambda=kn$. Comparison in the leading
third-layer slot gives
$$
 \begin{aligned}
 H&=t^2+(kU+nU^2)t+gU^3,\qquad g=1+7\lambda/3,\\
 T&=t^3+(kU+nU^2)(h_0t^2+jt)+k^2U^2j't+
                      U^3(\widehat g t+\ell),\qquad
                         \widehat g=1-\lambda/3 .
 \end{aligned}                                                       \tag{1}
$$
In detail, the third leading slot of $T^3H$ is
$g+3(g-8\lambda/3)+6(h_0^2+h_0)\lambda=4g-28\lambda/3$.
Other terms in (2) cannot affect this slot. Relative to the
pure leading power, first and second layer terms each drop
at least one $t$ degree and third-layer terms at least two.
Terms in the output with a further pure degree drop cannot
contribute. The fourth-product guard is consequently
$$
                          b_*=1+77\lambda/9 .
$$

Write the two factors with all layers included as
$$
 \mathsf F=F+(kU+nU^2)F_1+k^2U^2F_2+U^3F_3,\qquad
 \mathsf G=G+(kU+nU^2)G_1+k^2U^2G_2+U^3G_3 .
$$
Subscripts on these factors denote layers, never $t$ coefficients.
Then $\deg G_1\le4,\ [t^4]G_1=2/3$, and $\deg G_2\le3$.
Indeed the change of $V_u$ in degree five in the first layer
is $2h$, and in degree four it is $2jk+(h+k)u$.
The second has the corresponding terms with $n$ plus
$k^2(2j'+h_0^2)$ in degree four. Thus
$$
      [t^4]F_1=2j-2a/3,\qquad [t^4]F_2=2j'+1/9 .
$$
Perform the following divisions with $\deg R^{(i)}<5$.
$$
 -FG_1=F_1G+R^{(1)},\qquad
 -FG_2-F_1G_1=F_2G+R^{(2)} .
$$
In addition to the respective fourth coefficients require
$$
 R^{(1)}=r(h_0t^2+jt)+s_0 t\bmod 1,\qquad
 R^{(2)}=rj't\bmod 1 ,
$$
where equality modulo 1 here means equality after discarding
the constant coefficient. In each division these are four
rows plus the fourth-coefficient row in the four low entries
of $G_i$ and the scalar $j$ or $j'$. The two systems have the
**same matrix**. Require this matrix invertible. This construction
is exactly the matching of the pure, first and second layers of
$\mathsf F\mathsf G+rT+s_0H$ outside the free readout.

## 2. A single candidate product

In (1) of the preceding paper, the two values of $P$ interpolate
an affine polynomial in the position $u$, say
$$
                P=A u+C,\qquad B=2a^2-b-C+(a-A)u .
$$
The formula for $B$ follows by matching $[t^4]\bigl(F+(a+u)G\bigr)$.
The scalars $A,C$ will be recovered in §3. Use
$$
 \begin{gathered}
 D_u=u^2-4P,\quad J=(uB-yD_u)/2,\qquad K=(B^2-y^2 D_u)/4,\\
 \phi_3=[t^3]F+(a+u)b-J,\qquad
 \phi_2=[t^2]F+(a+u)c-K .
 \end{gathered}
$$
These are obtained by matching degrees three and two of the
pure term of $V_u$. The remaining pure coefficients set
$\phi_1,\phi_0$. Put
$$
  M_i=[t^i]\bigl(F_1+(a+u)G_1\bigr),\qquad
  N_i=[t^i]\bigl(F_2+(a+u)G_2\bigr).
$$
Here $M_i,N_i$ name desired coefficients, distinct from the
two raw entries of the product block. Define
$$
 \begin{aligned}
 c_0&=M_3-h_0B-ju-2P,&
 c_1&=M_2-jB-J-h_0\phi_3,&
 c_2&=M_1-j\phi_3-\phi_2,\\
 d_0&=N_3-uj'-h_0(2j+u),&
 d_1&=N_2-Bj'-h_0c_0-j^2-ju-P,&
 d_2&=N_1-jc_0-c_1-j'\phi_3 .
 \end{aligned}
$$
The compatibility equations for the two lower layers are
$$
         f=c_2-(B-yu)c_0/2-yc_1=0,\qquad
         q=d_2-(B-yu)d_0/2-yd_1=0 .                               \tag{2}
$$
To verify them set $Z=(uc_0-2c_1)/D_u$ and
$Z'=(ud_0-2d_1)/D_u$, assuming $D_u>0$.
The raw pairs of entries $(M_1,K_1),(M_2,K_2)$ of the product
block are $k(c_0,Z)$ and $n(c_0,Z)+k^2(d_0,Z')$.
These choices match the coefficients in degrees three and two.
Degree one gives (2). The two independent constant readouts
$\phi_U,\phi_{U^2}$ match the two remaining constants.
This proves necessity and sufficiency for the lower layers.

The degrees of $f,q$ in $u$ are at most two, and in $y$ they
are at most two and one respectively. Both have degree at most
one in $u$ after setting $y=a-A$. Writing $Y=y-(a-A)$,
$$
 f=f_2Y^2+f_1Y+f_0,\quad q=q_1Y+q_0,\qquad f_2=-11D_u/12 ,
$$
gives the polynomial
$$
                P_*(u)=f_0q_1^2-f_1q_1q_0+f_2q_0^2                \tag{3}
$$
of degree at most five. Require $P_*$ not identically zero and
$q_1(u)\ne0$ at the two selected positions. Thus each is recovered
by a distinct root of (3) with $y=a-A-q_0/q_1$.

## 3. Eliminating the dependence on the positions in four slots

Write $L_i=[t^iU^3]V_u$. Expanding the product with the normalized
entries from §2 gives
$$
 \begin{aligned}
 L_4={}&2\widehat g+2\lambda h_0^2,\\
 L_3={}&2\ell+u(\widehat g+g)+2\alpha h_0j'
                           +2\lambda h_0(2j+u),\\
 L_2={}&u\ell+2Pg+B\widehat g+
        \alpha(2jj'+uj'+d_0h_0)+2\lambda(j^2+uj+P+c_0h_0),\\
 L_1={}&B\ell+Jg+\phi_3\widehat g+
        \alpha(c_0j'+d_0j+d_1)+2\lambda(c_0j+c_1),\\
 L_0={}&\phi_3\ell+\phi_2g+
   \alpha(c_0d_0-D_u ZZ')/2+\lambda(c_0^2-D_u Z^2)/2 .
 \end{aligned}                                                     \tag{4}
$$
**Cancellation.** Each of $L_4,L_3,L_2,L_1$ is affine in $u$
and independent of $y$. This holds before solving (2).
For instance in $L_1$ the direct coefficient of $J$ is
$g-\widehat g$, canceled by the coefficient
$-2\lambda(1-h_0)$ in $2\lambda c_1$.
The [symbolic calculation](quartic_marks44.py) verifies these
identities and the following coefficient formulas directly.

For two distinct positions, matching those four slots is therefore
equivalent to the affine identities
$$
               L_i=[t^i]\bigl(F_3+(a+u)G_3\bigr)
                    \qquad(i=1,\ldots,4).                         \tag{5}
$$
First take $\deg F_3\le4,\ \deg G_3\le3$.
Match the ten coefficients of the output and the two in $L_3$:
$$
 \begin{aligned}
 W={}&F G_3+F_3 G+\alpha(F_1G_2+F_2G_1)+2\lambda F_1G_1+
                       r(\widehat g t+\ell)+s_0g,\\
 [t^3]G_3={}&2+4\lambda/3,\qquad
 [t^3]\bigl(F_3+aG_3\bigr)=2\ell-2\alpha j'/3-4\lambda j/3 .                 \tag{6}
 \end{aligned}
$$
This gives twelve linear equations for the nine coefficients and
$\alpha,\lambda,\ell$. Require invertibility. The top row and the
given $[t^3]G_3$ imply $[t^4]F_3=2-4\lambda/9=L_4$.
Take $\alpha\ne0$, $b_*=1+77\lambda/9\ne0$. The coefficient of
$u$ in $L_2$ is $b_* A$ plus a term independent of $A,C$.
Its constant term is $b_* C$ plus a term independent of $A,C$.
So (5) at $i=2$ recovers $A,C$. The only remaining continuous
conditions on the four shape parameters are the **two scalar
equalities** in (5) at $i=1$.

Now test (3). At each real position with $q_1\ne0,D_u>0$
require the last equality
$$
                      L_0=[t^0]\bigl(F_3+(a+u)G_3\bigr).                   \tag{7}
$$
This test still depends on the individual position. Two distinct
successful positions give the requested products by (1) of the
preceding paper with the recovered $k=\sqrt[3]\alpha$ and
$n=\lambda/k$. All steps are reversible with the displayed
guards. At a regular inverse the direct implicit function
argument there applies. We do not assert regularity merely from
a successful finite test, and no exclusion is made on vanishing
pivots outside this open part.

## 4. All six counts for one pure shape

Take
$$
                   G=t^5-t^4+t^3/2+t/16-1/32 .
$$
The remainder has degree at most three. The first matrix of §1
has determinant $-917/131072$ in the script's order, and the
twelve-row determinant in §3 is
$$
           -11707147403468403145274499135971/
                    42295370196570362615955456 .
$$
Hold the pure shape fixed, and in the lower-layer test only
vary $A,C$. The following table counts the distinct positions
of (2) by their values of $u$.

| $A$ | $C$ | real quintic roots | with $D_u>0$ |
|---:|---:|---:|---:|
| $1/2$ | $0$ | 1 | 0 |
| $1$ | $1/2$ | 3 | 1 |
| $-2$ | $-1/2$ | 3 | 2 |
| $1/2$ | $-1/2$ | 3 | 3 |
| $-1/2$ | $0$ | 5 | 4 |
| $0$ | $0$ | 5 | 5 |

Run [quartic_marks44.py](quartic_marks44.py) with SymPy and
assertions enabled. It expands a product through order three,
checks the two compatibility equations and the affine slots,
constructs the two linear systems, and forms the six resultants.
Each is square-free of degree five and relatively prime to
$q_1$. Real root isolation with rational endpoints verifies
the signs of $D_u$ on every interval. Thus the counts persist
on open sets in the displayed lower-layer problem.
See the [replay](quartic44-replay.txt).

The table concerns available positions before (7). It gives
neither the number of accepted positions for a prescribed $W$
nor a real density conclusion for all degree-44 targets.
