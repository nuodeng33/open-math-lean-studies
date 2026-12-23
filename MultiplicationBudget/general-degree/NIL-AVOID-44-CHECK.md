# Checks on the nilpotent sign criterion at 44

This note checks the exceptional shapes and some divisions in
[NIL-AVOID-44](NIL-AVOID-44.md). They concern $U^4=0$ and the
nine cubic entries. The criterion there requires both signs on the
same connected component. This note does not establish that requirement.

## 1. An alternative rank calculation

[The independent verifier](nil_rank44_direct.py) obtains the pure
remainder by multiplying the previous remainder by $t$ eleven
times and reducing its single highest term. It works in reverse
variable and row orders over the field with 65537 elements, using
the variables $(e,d,c,b,a)$, the rows $(8L,2S,r,R_4)$ of $\Gamma$
and all determinants by the permutation formula. Write $M$ for
the resulting derivative over the integers before reduction.

Let $\mathcal L$ be the determinant of its four columns in
$(e,d,c,b)$. Take the cofactor column $z$ of the first row in
that square matrix and append a zero. Thus
$$
               Mz=(\mathcal L,0,0,0)^{\mathsf T}.
$$
On $\operatorname{rank} M=3$ we have $z\in\ker M$.
Suppose the second derivative in every kernel direction belongs
to the image of $M$. Then the single weighted-degree-30 equation
$$
                     \mathcal J=z\cdot\nabla\mathcal L=0
$$
is necessary. Indeed if $z=0$ this is automatic. Otherwise the
last three rows are independent, hence the first coordinate vector
does not belong to the column space of this rank-three matrix.
Differentiating the displayed identity along $z$ gives
$$
             (\mathcal J,0,0,0)^{\mathsf T}
                =d^2\Gamma(z,z)+M\,dz(z)
$$
in the reversed row convention, proving the assertion.
This avoids all augmented Hessian minors.

The script takes monomial multiples in a single weighted degree.
Here $I_j$ denotes all $j$-minors and an omitted $a$ is set to zero.

| Equations | Variables | Degree | Rows | Full column rank |
|---|---|---:|---:|---:|
| $R_4,I_3$ | all | 30 | 2,980 | 674 |
| $R_4,I_4,b^3+5c^2$ | omit $a$ | 60 | 1,245 | 419 |
| $R_4,I_4,\mathcal J$ | omit $a$ | 60 | 1,000 | 419 |

A nonzero maximal minor modulo this prime is nonzero over the
rationals. In the first calculation all pure powers except that
of $d$ occur among the columns. A three-row minor is nonzero on
the punctured $d$ axis. In the other two all pure powers occur.
Thus the only common zero on each indicated slice is the origin,
over the complex numbers as well. The dimensions before the cuts
are at most zero, two and one respectively on $R_4=0$. The cuts
can reduce dimension by at most their number at the origin, which
belongs to the closure of every component by weighted homogeneity.

## 2. The vanishing head of the first layer

Use the original $j,m$ convention of NIL-AVOID-44 §3 and write
$F_{ij}=[t^j]F_i$, with analogous notation for $G$. For $k=0$
put
$$
 \begin{aligned}
 A&=F_{13}-2aj,\\
 B&=F_{12}+aG_{12}-j(2a^2-b),\\
 C&=F_{11}+aG_{11}-j(F_{03}+ab).
 \end{aligned}
$$
Here $F_{03}$ refers to the pure quotient. Expanding the first
error in (2) there gives
$$
 \begin{aligned}
 f_1={}& C+u(G_{11}-jb)
       +(2ju-A/2)(2a^2-b+au-P)\\
       &+y\big(jP-2ju^2+u(A/2-G_{12}+ja)-B\big).
 \end{aligned}
$$
If $k=n=0$, the second error is obtained by replacing
$(F_1,G_1,j)$ with $(F_2,G_2,m)$ in this expression, then
adding $j^2y-j(A-3ju)$ with the original $j,A$. These formulas
come directly from $A_1=A-3ju$ and $[t^3]G_1=-2j$.

For $j\ne0$ the coefficient of $P$ in $f_1$ vanishes at
$y=2u-A/(2j)$. Substitution leaves a cubic with leading term
$-4ju^3$. Thus the polynomial linear in $P$ is primitive.
After subtracting $(m/j) f_1$ the second equation has degree
at most two. If it vanishes identically, the $P$ and $y$
coefficients give $F_{23}=G_{22}=0$ and $F_{22}=j^2$
in the subtracted layer. Degree seven of the product equation
then gives $G_{21}=3j^2$, since the original mixed product
has coefficient $-4j^2$ there. The remaining $u$ coefficient
is $G_{21}+3j^2=6j^2$, which is nonzero.

If $j=m=0$, the adjustment vanishes. The displayed formula gives
the proportionality reduction of §3 directly. In particular
when $H=F_{13}=-G_{12}\ne0$, vanishing of the second error
after proportional subtraction forces its two polynomials to
be constant. Then $G_2=0,\ F_2=H^2$ by degrees six and five.
The ensuing identities $G=VT+D_0$, $FT-GV$ constant, with
$V=F_1/H,T=-G_1/H$, force the contradiction given there.
One independent expansion uses $T=t^2+pt+q$ and
$V=(t+h_0)T+c_0$. The top four coefficients of $V^3T-t^{11}$
successively force $p=-3h_0/4$, $q=21h_0^2/32$,
$c_0=-77h_0^3/96$ and $77h_0^4/512=0$.

## 3. A putative whole line of positions

On the indicated shape open set, the coefficient $q_1$ in
the second mark equation on $P=Au+C$ is quadratic with nonzero
leading coefficient. The constant term $q_0$ in the shifted
$y$ variable has degree at most one. If the lower eliminant
were identically zero, then at large $|u|$ the reciprocal variables
would be
$$
        v_0=1/u,\qquad Y=a-A-Cv_0,\qquad z=C-uq_0/q_1 .
$$
In particular $z$ is analytic at $v_0=0$. The simple root
and the nonzero second pivot put this path on one of the actual
implicit branches, so $A=a-Y(0)$ and $C=-Y'(0)$.
On these three tangent lines the coefficient at $u^3$ of the
specialized eliminant is respectively $72,87,95$ modulo 127
by [the secant calculation](NIL-SECANT-44.md). This nonvanishing
at **every** root survives on a nonempty shape open set by taking
the norm over the cubic. Thus no choice of affine line escapes
the finite-position argument on that shape open set.

Use `python -B nil_rank44_direct.py` with python-flint and assertions
enabled. See the [independent output](nil-rank44-direct.txt).
