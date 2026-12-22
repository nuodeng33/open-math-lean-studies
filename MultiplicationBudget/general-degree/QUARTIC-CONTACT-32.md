# A four-dimensional linear space from third-order contact

Use the limiting B chart of [QUARTIC-CONIC-32 §6](QUARTIC-CONIC-32.md).
The target in $\mathbb R[t,y]/(y^4)$ is
$$
       t^8+y^3 W(t),\qquad
       W=3t^6+p t^5+m t^4+w t^3+u t^2+v t+z .
$$
We study solutions with a nonzero leading first-layer coefficient
$k$ and a minor $\Delta\ne0$ defined below. All 52 interval
certificates on the two lines in the cited paper meet these
conditions.

**Reduction.** The five pure parameters must give a contact of
order at least three for a scalar function on a curve. The two
contact conditions are independent of $W$. Once a shape passes
both conditions, the allowed $W$ lie in the span of four explicit
polynomials of degree at most six. Testing membership with a
nonzero cubic amplitude and a pivot inequality suffices. At every
regular solution this span has dimension exactly four and the
shape locus is locally a smooth three-dimensional manifold.
On a further open set one may specify three real parameters and
solve a cubic to obtain the shapes.

**Fourth order.** Each full line of [the preceding paper](QUARTIC-CONIC-32.md)
contains a solution with order exactly four. Along the local
regular B inverse the third coefficient changes sign there.
This is a degeneracy of the pure map with four outputs held
fixed. The derivative of the lifted fifteen equations stays
invertible. These statements concern limiting systems with
specified supports. They do not classify all six-product
programs or decide their real density.

## 1. Five pure parameters

Use $x=(A,B,C,d,e)$ and set
$$
       P=t^3+A t^2+B t+C,\qquad D=t^2+d t+e,\qquad q=A+d/2 .
$$
For a polynomial $H$ of interest, do the two monic divisions
$$
       H=PJ+R,\qquad J=DK+V,
       \qquad \deg R<3,\quad \deg V<2.
$$
Subscripts denote coefficients in $t$. Put $\beta=R_2$ and
$$
 \begin{split}
 T_H&=(\beta,R_1-\beta d,K_1-B+2qd),\qquad \nu_H=V_1,\\
 G_H&=(T_H,\nu_H,K_0-C+2qe,V_0,R_0-\beta e).
 \end{split}                                                     \tag{1}
$$
Unless otherwise indicated use $H=t^8$ and omit the subscript.
Write $S=(B,C,e)$ for the three adjustable coordinates.
The minor $\Delta=\det T_S$ is
$$
 -A^8+4A^6B-6A^4B^2+8A^3BC-12A^2C^2+24AB^2C-9B^4-12BC^2 .
$$
On $\Delta\ne0$, holding $q,T$ fixed determines a curve $X(s)$
through $x$ by the prescription $d(s)=d+s$. Write
$$
 X(s)=x+sX_1+s^2X_2+\cdots,\qquad
 \nu(X(s))=\nu(x)+\sum_{j\ge1} c_j(x)s^j .
$$
All the coefficients are rational functions regular here.

In the full B system the coordinates before division have the
following dependence on $y$:
$$
 \begin{aligned}
 A(y)&=A-(ky+ny^2)/2,& d(y)&=d+ky+ny^2,\\
 B(y)&=B+jy+m'y^2+(g-3kn)y^3,&
 C(y)&=C+iy+ly^2+ry^3,\\
 e(y)&=e+v'y+w'y^2+gy^3 .
 \end{aligned}                                                    \tag{2}
$$
The fifteen original equations say that the first four entries
of $G_{t^8+y^3W}(x(y))$ have vanishing coefficients in
$y,y^2,y^3$ and the last three have vanishing coefficient in
$y^3$. For example one may use $\beta(y)$ instead of $\beta(0)$
inside $R-\beta D$ after imposing all three positive orders
on $\beta$. These are invertible triangular row operations.

Since $\Delta\ne0$, the first two orders of the first three
entries are equivalent to
$$
      x(y)=x+kX_1y+(nX_1+k^2X_2)y^2+O(y^3).
$$
In particular the six remaining first and second layer entries
are determined. The two orders of the fourth equation now read
$k c_1=0$, $n c_1+k^2 c_2=0$. As $k\ne0$, these give precisely
$$
                              c_1=c_2=0 .                         \tag{3}
$$

## 2. The four columns

Define the linear isomorphism
$$
   J_x(W)=G_{t^8+W}(x)-G(x),\qquad \deg W\le6 .
$$
Indeed the two divisions of $W$ give remainders of lengths three
and two and a quotient of length two. In (1) the multiples of
$\beta$ are restored by the first entry. Use $e_B,e_C,e_e$
for coordinate vectors at $x$. At a shape satisfying (3) put
$$
 \begin{aligned}
 Z_1&=D^2 G[X_1,X_2]+D^3G[X_1,X_1,X_1]/6,\\
 Z_2&=D^2G[X_1,X_1]-3 DG[e_B],\\
 Z_3&=DG[e_B+e_e],\qquad Z_4=DG[e_C].
 \end{aligned}
$$
Here derivatives are in $x$. The last seven equations are exactly
$$
       J_x(W)+\alpha Z_1+\lambda Z_2+g Z_3+r Z_4=0,\quad
       \alpha=k^3,\qquad \lambda=kn .                              \tag{4}
$$
This follows by expanding (2) through order three. The
$-3DG[e_B]$ term comes from the actual shape constraint on
the twelve. No choice of $n$ is lost. A real solution of (4)
with $\alpha\ne0$ gives $k=\sqrt[3]\alpha$ and $n=\lambda/k$.
With the prescribed leading coefficient of $W$, the row
$K_1-B+2qd$ gives $g=1+5\lambda/2$. The fourth gate thus has
the required nonzero normalized pivot exactly when
$1+10\lambda\ne0$.

This proves both directions in the specified open set. Six
parameters were eliminated by invertible pivots and the change
$(k,n)\mapsto(\alpha,\lambda)$ has determinant $3k^3$. Hence
regularity of the fifteen equations is equivalent to invertibility
of the derivative of (3) and (4) in the five pure coordinates
and the four scalar coefficients. In particular the four
columns are independent there, as are the two differentials
of (3). The implicit function theorem gives the claimed local
dimension. In projective terms one may first compute the shape,
then test membership by the three linear conditions annihilating
these four columns.

### Constructing the shape by a cubic

Specify $A,B,C$ with $\Delta\ne0$. The first two orders of
$\beta$ and $R_1-\beta d$ are equivalent to
$\beta(s)=\beta(0)+O(s^3)$ and
$R_1(s)=R_1(0)+\beta(0)s+O(s^3)$. They determine $B_1,C_1$
and $B_2,C_2$ independently of $d,e$, since $R$ uses only $P$.
The third entry of $T$ is
$A^2+3Ad-2B+2d^2-e$. Hence
$$
 e_1=2A+5d/2-2B_1,\qquad e_2=3/4-2B_2 .
$$
From the second division,
$$
 \begin{aligned}
 \nu={}&A^4+A^3d-3A^2B+A^2d^2-A^2 e-2ABd+2AC\\
       &+Ad^3-2Ade+B^2-Bd^2+Be+Cd+d^4-3d^2e+e^2 .
 \end{aligned}
$$
Consequently $c_1$ is affine in $e$ with slope $3(A-B_1)$
and has degree at most three in $d$ at $e=0$. Likewise $c_2$
has slope $-3/4-3B_2$ and degree at most two at $e=0$.
With both slopes nonzero, eliminate $e$ by $c_1=0$ to obtain
a cubic in $d$. Its degree is exactly three since the leading
$d^3$ term of $c_1$ at $e=0$ is $-4d^3$.
Every such triple has at least one real shape. For example
$(A,B,C)=(1,0,0)$ gives
$$
 B_1=-7,\quad C_1=-8,\quad B_2=231/4,\quad C_2=285/4,\qquad
 6e=d^3+11d^2+7d+3,\quad 29d^3+34d^2+29d-168=0 .
$$
A real shape still has to pass (4) and the pivot test.

## 3. A fourth-order event with a regular full inverse

Use the same coordinate order $S$ as in §1. Define
$$
   \Omega(x,W)=\det
    \begin{pmatrix}
         T_S &(J_x W)_{1:3}\\
         \nu_S &(J_x W)_4
    \end{pmatrix},
$$
where the right column uses one-based indices. Then at every
solution of (3) and (4),
$$
                   \Omega=-\Delta k^3 c_3 .                       \tag{5}
$$
Indeed compare (2) with $X(ky+ny^2)$. They differ first in
order three, in the slots $S$ alone. From the first three
output equations this difference at order three equals
$-(T_S)^{-1}(J_x W)_{1:3}$. The fourth equation is therefore
$k^3 c_3+\Omega/\Delta=0$, by (3). The program uses the negative
of each determinant, which leaves the quotient unchanged.

Use the negative arc of mode one from
[§6 of the conic calculation](QUARTIC-CONIC-32.md), with parameter
$s$ now denoting the position on the arc. For either of the two
choices $(u,v)=(0,1),(51,50)$ the six labels are
$$
 \left(s/10,s^2,-s^3/1000,us^4/10^4,-vs^5/10^5,-1\right).
$$
The original labels have $p=-1,m=100,w=1$ and $z=-10^6/s^6$.
Adjoin $\Omega=0$ to the fifteen equations. The
[interval calculation](quartic_contact32.py) proves, for each
choice, an isolated real root in $0.293<s<0.295$ with
$$
 |\Delta|>0.028,\quad k>0.56,\quad 1+10kn<-0.90,\qquad
               2.56<c_4<2.58 .
$$
The first three coefficients vanish exactly by (3) and (5).
The derivative of $(c_1,c_2,c_3)$ with respect to $(B,C,e)$,
holding $A,d$ fixed, has determinant below $-1050$.
The original fifteen-row determinant is greater than 14 in
the order of [the line verifier](quartic_lines32.py), and the
augmented derivative in the fifteen variables and $s$ is
invertible as well. The Schur complement shows that $\Omega$
has nonzero derivative along the local inverse parametrized
by $s$. Thus $c_3$ changes sign by (5) even as the full program
remains regular. This also holds in the original $z$ parameter
since $dz/ds\ne0$ and undoing the formal homogeneous scaling
multiplies the contact coefficients by nonzero smooth factors.

## 4. Verification details

Run `python -B quartic_contact32.py` with assertions, SymPy,
python-flint, the [line verifier](quartic_lines32.py) and its
[data](quartic-lines32.json). See the
[replay](quartic-contact32-replay.txt). The script first
reconstructs the degree-18 center polynomials from the line
verifier. The minimum lower bound on $|\Delta|$ over those 52
tubes exceeds $0.00024$. It evaluates the determinant polynomial
on the full center polynomial, bounds the oscillation by the
sum of nonconstant absolute coefficients and adds $2^{-36}$
times the sum of derivative bounds on the enclosing box. This
last statement uses the line verifier's root enclosures.
The determinant formulas and the sample cubic are also checked
by exact symbolic division.

For each fourth-order event use the corresponding arc seed for
$1/4\le s\le3/8$, starting at $s=5/16$. Nine Newton steps propose
a center $x_*$ for the augmented system $f$, without assuming
their convergence. With $r=2^{-70}$, $U=x_*+[-r,r]^{16}$ and
$B_0=\operatorname{mid}(f'(x_*)^{-1})$, the program verifies
$$
 \|B_0 f(x_*)\|_\infty/r+
        \sup_{x\in U}\|I-B_0 f'(x)\|_\infty<10^{-14}.
$$
It differentiates by coefficient extraction and uses 160-bit
balls. This is a contraction into $U$, and proves the required
invertibility throughout. The remaining quantities are enclosed
on the same box.

To compute the contact coefficients, substitute an increment
$\lambda$ in $d$ and $-\lambda/2$ in $A$ and solve order by order
in $S$ through degree four, always using $T_S(x)$ at order zero.
For the derivatives with respect to the base point, the constant
term of the derivative of $X(\lambda)$ is the identity.
All positive coefficients in rows $A,d$ are zero. The other
three rows follow recursively by setting each positive order of
$DT(X(\lambda))D_xX(\lambda)$ to zero. Multiplication by
$D\nu(X(\lambda))$ then gives the three rows used in the minor
test. Enclosures of zero at orders one to three only serve as
cross-checks. Their exact vanishing follows from the equations.
