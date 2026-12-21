# One scalar and one rank-two sign test in history 35

Consider the thirteen-dimensional residual problem of
[SQUARE-35 §4](SQUARE-35.md) at general fixed linear data.
The [three-choice reconstruction](THREE-35.md) works directly
with three scalars and polynomial equations. Here there is a
different description by a single algebraic branch. Its first
derivative recovers a symmetric matrix pencil of size five.
An involution singles out two of its four finite eigenvalues.
One real positive-semidefiniteness test then handles **all** real
labels, including the requirement for two distinct positions.

## 1. The scalar and the fields

Fix the same $S,V,A$ and let
$$
 \mathcal H=V+SV+\langle A,SA\rangle,\qquad
 \mathcal D=(V^2+SV^2)/\mathcal H,\qquad \mathcal V=V/\mathbb R .
$$
The dimensions of $\mathcal D,\mathcal V$ are thirteen and five.
After dividing the target class by $Q_{12}^2$ and $Q,D,E$ by
$Q_{12}$, the equations are
$$
 R=-SD^2-2DE+(cS+e)(Q^2-E^2)\quad\text{in }\mathcal D,\qquad
 Q=Q_0+\lambda S,\qquad (Q_0)_{12}=1 .                              \tag{1}
$$
Here $Q_0$ is fixed, $D,E\in\mathcal V$ and $\lambda,c,e$ are scalar
variables. All products in (1) are independent of the representatives
modulo constants. Put
$$
 d=D_{12},\qquad f=E_{12},\qquad j=c-d^2-c f^2 .                    \tag{2}
$$
Use the field $k_0$ of the fixed data in characteristic zero, and
write $K=k_0(R)$ for the rational function field in the thirteen
target coordinates. Then
$$
          [\,k_0(D,E,\lambda,c,e):K(j)\,]=4 .                       \tag{3}
$$
The four labels are two independent signs on the half-differences
at the two positions. In particular the scalar separates the
unlabelled solutions. For a general real $R$, each real value of
$j$ on the algebraic cover gives four admissible real labels
or none. The test in §3 decides which case holds.

The map (1) is dominant and generically finite by §4. Use the
derivative $\Lambda=\mathrm d_R j$ on a regular branch, holding
the fixed data unchanged. Its entries are in $K(j)$ by separability,
using implicit differentiation of the minimal polynomial.
Thus all assertions are on general fibers. No derivative at a
ramified specialization is required.

## 2. A pencil and an involution

Form two symmetric bilinear forms on $\mathcal V$:
$$
 M(U,V')=\Lambda(SUV')-U_{12}V'_{12},\qquad
 B(U,V')=\Lambda(UV').
$$
In both expressions apply $\Lambda$ to the class in $\mathcal D$.
In particular $B(S,\cdot)=0$. Differentiating (1) and (2) in
$D,E,\lambda,c,e$ gives respectively
$$
\begin{gathered}
 MD+BE=0,\qquad BD+(cM+eB)E=0,\qquad M(S,Q)=0,\\
 M(Q,Q)=M(E,E),\qquad B(Q,Q)=B(E,E) .                              \tag{4}
\end{gathered}
$$
The third equation uses $c\ne0$. It recovers
$\lambda=-M(S,Q_0)/M(S,S)$. Set
$$
 U_0=M(Q,Q),\quad V_0=B(Q,Q),\quad k=\Lambda(R)-j .
$$
Applying $\Lambda$ to (1) and using the first two equations of (4)
yields
$$
                          k=cU_0+eV_0 .                            \tag{5}
$$

Let $z_1,z_2$ be the two roots of $z^2-ez-c=0$, and put
$r_i=z_i/c$. The first two equations of (4) give
$$
         (M+r_i B)Z_i=0,\qquad Z_i=D+z_i E .                        \tag{6}
$$
Generically both vectors are nonzero. In any fixed basis of
$\mathcal V$ the determinant $\chi(r)=\det(M+r B)$ has degree
at most four since $B(S,\cdot)=0$. Generically it has degree four
and is square-free. As $c=-1/(r_1r_2)$ and $e=c(r_1+r_2)$,
equation (5) gives
$$
 k r_1r_2+V_0(r_1+r_2)+U_0=0,\qquad
             \iota(r)=-\frac{V_0r+U_0}{kr+V_0}.
$$
This is an involution since $V_0^2-kU_0\ne0$. The two $r_i$
are exchanged by it. The monic gcd
$$
           g(r)=\gcd\big(\chi(r),(kr+V_0)^4\chi(\iota(r))\big)       \tag{7}
$$
has degree exactly two, by (6) and the upper bound from the
specialization in §4. Thus its roots are precisely $r_1,r_2$.
Both $c,e$ are recovered by their symmetric expressions.
The involution is required here. Knowing only two arbitrary
zeros of the determinant would not ensure (5).

## 3. Exact reconstruction of the labels

Since $r_1\ne r_2$ and the forms are symmetric,
$B(Z_1,Z_2)=M(Z_1,Z_2)=0$. Also $E=(Z_1-Z_2)/(z_1-z_2)$.
From the last two equations of (4) it follows that, for
$\{i,j'\}=\{1,2\}$,
$$
 \frac{B(Z_i,Z_i)}{(z_1-z_2)^2}
           =\nu_i:=\frac{U_0+r_{j'}V_0}{r_{j'}-r_i}.               \tag{8}
$$
At a simple root, the adjugate of $M+r_iB$ is a nonzero scalar
times $Z_i Z_i^{\mathsf T}$. Taking its contraction with $B$
gives $\chi'(r_i)$. Hence the two symmetric tensors
$$
 C_i=\nu_i\,\frac{\operatorname{adj}(M+r_i B)}{\chi'(r_i)}
        =\frac{Z_i Z_i^{\mathsf T}}{(z_1-z_2)^2},\qquad
 C=C_1+C_2                                                        \tag{9}
$$
are determined up to simultaneous exchange of their indices.
In particular $C$ is rational over $K(j)$ and can be obtained by
taking a trace in the quadratic algebra of (7).
It has rank two. For instance the nonzero, $B$-orthogonal vectors
in (8) are independent, since $\nu_i\ne0$ by (5) and the guards
on (7).

Each $Z_i$ is determined up to sign, after which
$$
           E=(Z_1-Z_2)/(z_1-z_2),\qquad D=Z_1-z_1 E .
$$
All four signs work. In fact the two middle products have
half-differences $Z_1,Z_2$ up to the common normalization, and
only their squares occur. Directly, with
$w_1=(1-z_2 S)/(z_1-z_2)$ and $w_2=(z_1 S-1)/(z_1-z_2)$,
$$
           SD^2+2DE+(cS+e)E^2=w_1 Z_1^2+w_2 Z_2^2 .
$$
The same identity on the twelfth coordinates at the coefficient
of $S$ shows that (2) is unchanged by either sign.
Exchanging the indices and vectors together gives exactly the
same $D,E$. Thus there are precisely four points above a general
$(R,j)$, proving (3).

For real $R$ and a real value of $j$ on the general cover,
the necessary and sufficient real test is
$$
 \boxed{\quad
    \operatorname{tr} C>0,\qquad
    (\operatorname{tr} C)^2-\operatorname{tr}(C^2)>0 .
 \quad}                                                           \tag{10}
$$
Indeed these two inequalities say that the real symmetric rank-two
matrix $C$ is positive semidefinite. If $r_1,r_2$ are nonreal
conjugates, the tensors $C_1,C_2$ are conjugate. Writing
$C_1=(x+iy)(x+iy)^{\mathsf T}$ gives
$C=2(xx^{\mathsf T}-yy^{\mathsf T})$ with independent $x,y$,
which fails (10). Thus (10) forces two real roots and hence
$e^2+4c>0$. For two real roots, each $C_i$ is a signed real
rank-one tensor. Since their ranges are independent, (10) holds
exactly when both signs are positive. This is precisely real
reconstructibility of both $Z_i$. Any real basis may be used,
as positive semidefiniteness is preserved under congruence.

Consequently the number of real solutions of (1) satisfying
$e^2+4c>0$ at a general real target equals four times the number
of real roots of the minimal polynomial of $j$ passing (10).
This statement does not evaluate that polynomial or show that
there is always such a root.

## 4. Exact arithmetic

The [independent verification](scalar_35.py) uses rational operations
and the following specialization:
$$
\begin{gathered}
 S=X^8,\quad L=X^4+X^2+X,\quad H=S+(X^4+X^2-X)/2,\quad
 T=SL+X^6,\quad A=T^2-(S+X^4)^2,\\
 Q=T+2S+X^4,\qquad D=T+S+X^2,\qquad E=2T+X,\qquad c=e=1 .
\end{gathered}
$$
Here $T-HL\in\langle S,X^4,X^2,X\rangle$. Use the ordered basis
$X,X^2,X^4,S,T$ in $\mathcal V$. Stack a basis of $\mathcal H$
and the thirteen derivative columns of (1), ordered by
$D,E,\lambda,c,e$. The resulting rank is 26, the full dimension
of $V^2+SV^2$. Applying $\Lambda$ gives zeros on the first thirteen
columns, then the derivatives of (2). This computes $\Lambda$
without choosing any coordinates in the quotient. The result is
$$
 (M(S,S),U_0,V_0,k)=(-8,84,-54,30)/19,\quad
 \chi(r)=-\frac{45(r^2-r-1)(87120r^2+328791r-213793)}{19808792}.
$$
The involution gcd in (7) is $r^2-r-1$. The two test quantities in
(10) are $5,22/5$. All degree, simplicity and nonvanishing guards
are checked in [the replay](scalar-35-replay.txt). For the gcd
degree the witness is an upper bound by the rank of the coefficient
system, using the fixed quartic degree of $\chi$.
These proper algebraic exceptions in the irreducible parameter
space can be discarded over general fixed data and then general
residual targets, by the square full-rank calculation.

## 5. The dual map has degree 24 and a real region of guaranteed existence

Now prescribe the **covector** $\Lambda$ and let the residual class
$R$ vary. Over general fixed data the rational map from the thirteen
parameters in (1) to $\Lambda$ is dominant and has degree 24.
There are six unlabelled solutions, indexed by all unordered pairs
of distinct zeros of $\chi$. In particular the Hessian of the scalar
branch with respect to the thirteen target coordinates is generically
invertible.

For dominance, the reconstruction above already proves finite
fibers on a dense open set. Indeed given $\Lambda$, first recover
$\lambda$ by (4). Choose any of the at most six pairs of distinct
finite eigenvalues. Equations (8) and (9) use only this pair and
$\Lambda$. Thus there are at most four sign choices per pair and
no other parameters remain. Here we have not used $j$ or (5) as
extra input. The source and the space of covectors both have
dimension thirteen. The differential of this dominant map is
generically invertible in characteristic zero. Composing with the
local inverse of (1) proves the Hessian assertion.

To see that every pair occurs, work in a basis with $T$ last and
the other entries of degree below twelve. On a line of covectors
$a\Lambda_0$ the determinant, divided by $a^4$, is
$$
             a(\chi_0(r)+E_0(r))-E_0(r),                            \tag{11}
$$
where $\chi_0$ is the determinant at $\Lambda_0$ and $E_0$ is
its principal minor with the last row and column removed. This
follows by varying the single constant correction in $M$.
One has $\deg E_0\le3$ since $B(S,\cdot)=0$. For a general
direction $\chi_0$ has degree four, is coprime to $E_0$, and the
discriminant in $r$ of (11) is square-free of degree six in $a$.
Indeed at the sample of §4
$$
                  E_0=15(142140r^2+64952r+23879)/2085136
$$
and the script checks these properties.

Consequently $r\mapsto E_0(r)/(\chi_0(r)+E_0(r))$ is a connected
four-sheeted rational cover with six simple branch values. Here the
discriminant is that of the binary quartic, allowing a root at
$r=\infty$. Its degree six excludes an extra branch value at
$a=\infty$. A simple zero gives just one double root, hence
a transposition on the four sheets. The loops about the branch
values generate a transitive group of transpositions, necessarily
the full symmetric group. This argument may be applied over the
complex numbers on any such line. The permutations on a line
are also permutations of the roots over the full covector space,
since the line loops avoid the discriminant there. This proves
transitivity on all six pairs for general fixed data.

The field of the unlabelled data is exactly the field over
$k_0(\Lambda)$ generated by the coefficients of the selected pair
$g$. In one direction use (7). In the other direction (9) gives
the two half-difference squares over the pair, exchanged when
the roots are exchanged. Their weighted sum in §3 recovers $R$
symmetrically, and $j=\Lambda(R)-cU_0-eV_0$. Thus the unlabelled
degree over the covector is six, proving the degree 24 assertion
by (3). Differentiating $k=\Lambda(R)-j$ on this dual branch also
gives $R=\mathrm d_\Lambda k$.

**Real consequence.** For a general real covector with four real
eigenvalues, at least one and at most four of the six pairs give
real programs. This region is nonempty in the joint real data,
since the sample in §4 has four distinct real roots and the
property persists on a neighborhood. The target is recovered
from the chosen pair. This is a real existence result for prescribed
covectors, leaving the question of coverage at prescribed residual
classes open.

Indeed take real kernel vectors $v_i$ at the four eigenvalues.
They lie in the four-dimensional space $M(S,\cdot)=0$, since
$B(S,\cdot)=0$. They are pairwise orthogonal for both forms, and
$B(v_i,v_i)\ne0$ by simplicity. Thus they form a basis there.
Write $Q=\sum x_i v_i$ by (4). With
$$
       p_i=(B(v_i,v_i),M(v_i,v_i)),\quad P=(V_0,U_0)
$$
we obtain $P=\sum x_i^2 p_i$. A nonnegative combination in a plane
reduces to at most two generators, by eliminating a coefficient
using a linear dependence whenever more than two are present.
For general covectors $P$ is not collinear with any $p_i$.
This last condition is the nonvanishing of $U_0+r_i V_0$ on
all four roots, verified by the sample of §4. Thus two generators
suffice with both coefficients positive. By (8), precisely such
pairs give real labels. Finally the two generators must lie on
opposite sides of the line through $P$, giving at most four pairs.

## 6. Four real eigenvalues over every general real choice of fixed data

In fact one can find a nonempty open set of the above real
covectors **for each general fixed real prefix and linear datum**.
Use the changed mean $T$ and the elementary quotient basis
[THREE-35 (2)](THREE-35.md). Write
$\mathcal F=\langle X^4,X^2,X\rangle$ in that order,
$T=S(L+\epsilon)+R_0$ with $\deg R_0\le6$, and $W=sS+w$
modulo constants with $T^2-W^2=A$.

For triples $a,b$ on degrees $6,5,3$, the two restrictions are
$M_{\mathcal F}=H(a),\ B_{\mathcal F}=H(b)$ with
$$
 H(a)=\begin{pmatrix}
 -S_6a_6-S_5a_5-S_3a_3&a_6&a_5\\
 a_6&0&a_3\\
 a_5&a_3&0
 \end{pmatrix}.
$$
Here $a_i=\Lambda(SX^i)$ are free, while $b_i=\Lambda(X^i)$
obey only $b\cdot((R_0)_6,(R_0)_5,(R_0)_3)=0$.
This follows by reducing $X^8$ by $S$ and using the basis above.
Put $\gamma=S_3-S_6S_5/2$. Then
$$
 \det H(a)=a_3\left(2(a_6+S_5a_3/2)(a_5+S_6a_3/2)+\gamma a_3^2\right).
$$
Assume the generic conditions $\gamma\ne0$ and $(R_0)_6\ne0$.
The second factor is a nonsingular conic, so the two-dimensional
plane for $b$ is contained in neither of the two zero sets.
Choose $H(b)$ nonsingular. Start with $a_3=0$ and take
$a_6a_5$ of opposite sign to $\gamma$. Then $\det H(a+r b)$
has a simple root at zero and two further real simple roots.
Indeed for $u=b_6+S_5b_3/2,\ v=b_5+S_6b_3/2$, the discriminant
of the conic factor divided by four is
$(a_6v-a_5u)^2-2a_6a_5\gamma b_3^2>0$.
This gives a nonempty open condition on $(a,b)$.

We may also arrange that $B$ on $\mathcal F+\mathbb RT$ is
invertible. This is an algebraic open condition which is nonempty
for general fixed data by the nonzero quartic coefficient in §4.
It meets the preceding real open set. In this choice the $B$
entries use only $a,b$ and $\Lambda(X^7)$, by reducing $TY$ for
$Y\in\mathcal F$ and $T^2\equiv W^2$ in the quotient.

Now $M(S,S)=\Lambda(S^3)$, $M(S,T)=\Lambda(S^2T)$ and all
three $M(T,\mathcal F)$ entries are independent coordinates.
Fix $M(S,\mathcal F)$ compatibly with $a$ by the single relation
$S^2L\equiv-SR_0$ and let $M(S,S)$ be large. Eliminating the
$S$ row and column by a Schur complement changes the
$\mathcal F$ block of $M$ arbitrarily little and leaves $B$
unchanged. Its three-root condition therefore persists.
Write $M'$ for the resulting four-dimensional form. Let
$T'=T-v_0$ with $v_0\in\mathcal F$ chosen so that
$B(T',\mathcal F)=0$. Use the three free mixed entries to impose
$M'(T',\mathcal F)=0$ as well. Then
$$
 M'(T',T')=M(T,T)-M(S,T)^2/M(S,S)-M'(v_0,v_0).
$$
Here $M(T,T)=M(W,W)-1$ is independent of the free mixed
entries. Thus $M(S,T)$ can be chosen to give a fourth real root
distinct from the other three, since $B(T',T')\ne0$.
The resulting four-simple-real-root condition is open, so all
remaining general guards in §5 can be imposed at the same time.
