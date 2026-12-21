# One scalar separates the degree-56 flags of history 25

Take the real centered monic model and the notation of
[MIXED-25](MIXED-25.md). Use the terminal convention with constants
included in both last inputs. Thus
$$
        N=F G+w,\qquad w\in V,\qquad a=[X^{16}]w ,                 \tag{1}
$$
where $F,G$ are monic of degree 28. Use only general targets.

**Theorem.** The scalar $a$ is primitive for the field of the
seventh space $W$ over the target. More precisely,
$$
          \mathbb Q(N,W)=\mathbb Q(N,a).
$$
The normalized ordered parameter field is a biquadratic extension of
this field. The two square classes can be taken as the discriminant
$\chi$ of the middle cubic and the last squared half-difference
scale $\Delta$ of MIXED-25. If $m_N(s)$ is the separable minimal
polynomial of $a$ over the target field, then the number of genuinely
real seventh spaces over a general real target in this history is
$$
 \#\{s\in\mathbb R:m_N(s)=0,\quad\chi(N,s)>0,\quad\Delta(N,s)>0\}. \tag{2}
$$
Here $\chi,\Delta$ use any fixed rational monic representatives,
and are invariant in sign under changes of the allowed bases.

Thus one can use the leading coefficient of the residual for
real selection. This statement does
not compute the minimal polynomial or prove positivity of (2)
for all general real targets.

## 1. The ordered chart and the inverse branch

All indices are zero based. Set $Q=X^4,\ S=X^2$ and use
$E=\langle1,X,S,Q\rangle$. Write $[i:j]_D$ for the combination of
the ordered list $D$ with the half-open list of entries $z_{i:j}$.
The first fourteen entries are
$$
\begin{aligned}
 H&=X^8+[0:6]_{(X^6,X^5,Q,X^3,S,X)},\\
 L&=Q+[6:8]_{(S,X)},\qquad M=Q+[8:10]_{(S,X)},\\
 T&=HL,\qquad P=(T+z_{10}H+[11:14]_{(Q,S,X)})M.
\end{aligned}
$$
Let $V$ also denote the ordered list $(P,T,H,Q,S,X,1)$.
The two ordered middle products are
$$
 U_j=(P+[j:j+5]_{(T,H,Q,S,X)})
                 (T+[j+5:j+9]_{(H,Q,S,X)})\qquad (j=14,23).
$$
Write $D=U_{23}-U_{14}$ and
$$
\begin{aligned}
 F&=U_{14}+z_{32}D+[33:40]_V,\qquad
 G=U_{14}+z_{40}D+[41:48]_V,\\
 w&=[48:55]_V,\qquad \Phi(z)=F G+w,\quad a=z_{48}.
\end{aligned}
$$
Let $J$ be the coefficient Jacobian of $\Phi$ on degrees 0 through
54. It is invertible generically by §5. Use $a$ also for the
corresponding local algebraic inverse-branch function. Its gradient
is $k=e_{48}^{\mathsf T}J^{-1}$. Every derivative of $a$ is in
$\mathbb Q(N,a)$ by separability and implicit differentiation of
its minimal polynomial. These are derivatives with respect to
the independent coefficients of $N$. The argument does not assume
that a scalar value at a singular specialization supplies derivatives.

## 2. Recover the octic and twelve

Along any direction in $E+\langle H,T\rangle$ one can vary the
readout linearly without varying $a$. Thus $k$ kills this space.
Moreover the Taylor coefficients
$$
           B_j(U)=[t^j]a(N+tU)
$$
vanish on it for every $j>0$. The function $a$ and its derivatives
are invariant under the four translations by $E$.

Represent the octic direction modulo $E$ by
$H_*=X^8+uX^6+vX^5+w_3X^3$. In the four-dimensional space on
these powers, the equation $k(U)=0$ leaves a projective plane.
The forms $B_2,B_3,B_4$ restricted there vanish at $H_*$.
Multiply them to total homogeneous degree six. The resulting
31 by 28 coefficient matrix has rank 27 generically by §5 and
the existence of the true direction. Its right kernel recovers the
degree-six Veronese point, hence the unique projective direction
rationally. Normalize its degree-eight coefficient.

Next put
$$
             k_j=[t^j]\,\nabla a(N+tH_*)\qquad(0\le j\le3).
$$
The four rows are in the same field. They annihilate
$E+\langle H,T\rangle$ since this remains the readout space along
the line. Work modulo $E,H_*$. The twelve direction has a
representative in the span of
$$
 X^{12}+uX^{10}+vX^9+w_3X^7,\quad
 X^{10}+vX^7,\quad X^9+uX^7,\quad X^6,\quad X^5,\quad X^3 .
$$
This follows from multiplying out $HL$ and removing degree eight.
The four rows leave a projective line in that six-dimensional space.
On the line $B_2$ and $B_3$ have exactly one common projective zero
by §5. Thus the monic representative of $T$ is recovered rationally.
Its entries at 10 and 9 recover $L$, and the invertible correction
in MIXED-25 §1 gives the original $H$ and then $T=HL$.

## 3. Recover the sixteen and the upper two-space

The quartic $M$ follows by comparing the target slots at 54 and 53
to the top of $P T$. Specifically,
$$
 M_2=N_{54}/2-2T_{10},\qquad M_1=N_{53}/2-2T_9 .
$$
Indeed $F,G$ agree in these drops and $P$ has head $TM$
through drop three. Now $k_0(P)=1$ and $k_j(P)=0$ for
$j=1,2,3$, by varying its readout along the entire $H_*$ line.
These four equations recover the four unknowns multiplying
$HM, QM, SM, XM$ in $P$. Their determinant is nonzero by §5.

Finally consider
$$
        \mathcal L=\{Z\in V^2\cap\Pi_{28}:
                 k_j(vZ)=0\ \ (v\in V,\ 0\le j\le3)\}.
$$
It contains $F,G$. For instance, varying the other final input
by an arbitrary element of $V$ holds $w$ unchanged, and the same
variation is available on the entire readout line. The domain
has dimension 22 by (2) of MIXED-25 or by direct multiplication.
The linear equations have rank 20 generically by §5. Therefore
$\mathcal L=\langle F,G\rangle$, and $W=V+\mathcal L$ is recovered.

Conversely $a$ is rational in $(N,W)$ by (6)–(8) of MIXED-25:
first recover the monic mean and the normalized difference and
then the constant corrections, obtaining the unique remainder
in $V$. This proves the asserted equality of fields.

## 4. Labels and reality

The recovered $W$ determines the unordered pair of middle products
and the unordered final pair over the two square roots in MIXED-25.
It determines each lower ordered coefficient in the present chart
by the stated linear formulas. There are exactly four generic label
choices. Indeed swapping the middle products is achieved by
exchanging the two blocks and sending both $z_{32},z_{40}$ to
their complements in one. Exchanging the final factors swaps their
entire blocks. These are commuting independent involutions fixing
$N,a$. Thus the upper bound of four is attained, the field extension
is biquadratic, and its two indicated square classes are independent.
After removing the exceptional specializations of these finite
algebraic formulas, distinct roots of $m_N$ correspond bijectively
to the complex flags. This proves (2).

## 5. Reproducible nonvanishing tests

[The script](mixed_scalar.py) uses numpy and python-flint.
Take $r_0=1$ and use the recurrence $r_{j+1}=48271r_j\bmod
2147483647$, setting $z_j=r_{j+1}\bmod1009$. The Jacobian determinant
is 789 modulo 1009 and $k_3=946$.

The coefficients of the chart have total degree at most fourteen.
For a target direction $U$ first solve $Jv=U$. Compute the coefficient
of $t^2$ in $\Phi(z+tv)$ and apply $-J^{-1}$ to it to get the next
inverse coefficient. Extend to orders three and four by the same
rule, using coordinate 48 of the inverse each time. The evaluations
are interpolated from 15, 29 and 43 values respectively. Each of the
15 points on the affine triangle for $B_2,B_3,B_4$ yields all three
directional coefficients. Homogenize at the appropriate degree
before forming the six-degree matrix. The rank is 27.

For the four rows in §2 one may replace $H_*$ by $H$, since the
difference belongs to $E$. The Jacobian along the corresponding
readout line is $J+t\,D_z H$. Successive coefficients of its
inverse row are thus obtained from $k_{j+1}=-k_j(D_z H)J^{-1}$.
The rank on the indicated six-vector space is four. On the remaining
projective line the two specialized forms in the chosen affine
coordinate have degrees two and three, and their gcd has degree
one. Full degrees rule out a common root at infinity. Equivalently
use the rank of the homogeneous Sylvester matrix. The four equations
for $P$ have determinant 129 and the 22-column test has rank 20.

All are tests of nonvanishing on the irreducible normalized chart.
The opposite rank inequalities and the common projective roots
follow from the true inputs. Consequently the rational recovery is
valid generically in characteristic zero. The dimension and finite
fiber argument of MIXED-25 extends it to all branches above a
general target.
