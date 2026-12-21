# First triple by matrices of orders six and three

Use the [degree-128 chart](TWELVE-FORWARD.md) and the symbols from
[the rank-two calculation](BLOCK-RECOVERY.md#4-a-one-dimensional-top-with-a-lower-ambiguity).
In [first_triple.py](first_triple.py) the function `first_count` takes Q, the ambiguity
basis restricted to S, p, and the two row lists den and num computed
in `single_head`. All calculations before the real sign test use rational
linear algebra on the supplied space.

## Fixed submatrix and the multiplication rules

Put $E=\langle X,X^2,X^4\rangle$ after centering. Use a basis in
the order $(E,H,T,P)$ with degrees $8,12,16$ in the last three slots.
Over the complex numbers
$$
 T=(H+a)L_1\bmod(E+\langle H\rangle),\qquad
 P=(T+b)L_2\bmod(E+\langle H,T\rangle)
$$
with $a,L_1,L_2\in E$ and $b\in E+\langle H\rangle$.
The ambiguity space on the six inputs has dimension five. Indeed
multiplication is injective on the positive symmetric square, and the
intersection with the old space consists of the five directions
without linear coefficient. The first three ambiguities have
representatives in $\operatorname{Sym}^2 E$. The defining products
of T and P give the remaining two representatives. Thus the last
three columns of every ambiguity are supported in E, with their
combined column space exactly $\langle L_1,L_2\rangle$ there.
The two lower factors are generically independent. This space can
be computed without the factors and is real for real input data.

Take a nonzero covector w on E annihilating that two-plane and extend
it by zero in the other slots. In the affine plane of lifts
$Q(t,v)=Q_0+tQ_1+vQ_2$, normalized by $Q_{PP}=1$, extract rows
$(w,H^*,T^*,P^*)$ and columns $(H^*,T^*,P^*)$. This fixed $4\times3$
matrix has rank at most two at every actual product direction. Its
four maximal minors are cubics. Assume the matrix of their coefficients
on $t^3,t^2v,tv^2,v^3$ is invertible. This excludes even a product
direction at infinity by homogenization. It also expresses those four
monomials in terms of
$$
 h=(1,t,v,t^2,tv,v^2)^t
$$
at every product direction. Reading off products by t and v gives
two matrices of order six satisfying $M_t h=t h,\ M_v h=v h$
there. No assertion about arbitrary vectors is needed.

## Three further linear constraints

Write the projected equation (4) as
$\alpha\lambda^2+\beta\lambda+\gamma=0$. It is necessary even if
$p=0$, since a true half-difference D has $V+\lambda k=D_TD$.
The degrees are at most $0,2,3$. In fact the degree-four term of
$VV^t-pR$ cancels because the degree-two part of R is the outer
square of the linear part of the mean. Pick i with $\alpha_i\ne0$.
Define
$$
 d_j=\alpha_i\beta_j-\beta_i\alpha_j,\qquad
 n_j=\gamma_i\alpha_j-\alpha_i\gamma_j .
$$
Then $d_j\lambda=n_j$ at every true point. Every quintic
$F=d_j n_k-d_k n_j$ vanishes there. These polynomials span the
three-row minors of $[\alpha,\beta,\gamma]$: up to sign they are
$\alpha_i$ times the minors using row i, and elimination of the first
column using that row expresses every other minor in their span.

For each F compute
$$
 z=\sum_{a,b}[t^av^b]F\,e_1^t M_t^a M_v^b.
$$
The rows $z,zM_t,zM_v$ annihilate h at the true points. This uses
only the two eigenvector identities and linearity in F. In particular
the matrices need not be proved to commute. Accumulate rows until
their last three columns have rank three. The witness below shows
that this is a generic condition. Solve for $t^2,tv,v^2$ in terms
of $(1,t,v)$. As before this yields matrices A,B of order three
with common right eigenvectors $(1,t,v)^t$ and eigenvalues t,v,
respectively.

Three independent product directions exist by the complex chart
promise. Their three vectors form a basis. At least one $c=0,1,2,3$
makes $N=A+cB$ have simple spectrum, since each pair can forbid
at most one c. Every product direction is then one of the three
eigenlines. If e denotes the first coordinate row, the matrix with
rows $e,eN,eN^2$ sends each of those vectors to
$(1,\rho,\rho^2)^t$ with $\rho=t+cv$. It is invertible by the
Vandermonde determinant. Its inverse expresses t and v as quadratics
in $\rho$. A direction is real exactly when $\rho$ is real.

Evaluate d and p modulo the characteristic polynomial. The common
gcd test on d checks that some denominator is nonzero at each
eigenvalue. This guarantees a unique real shift at each real
direction. The sign test also requires p to be coprime to the
characteristic polynomial and counts the real roots with $p>0$.
This is the required split count by (4). Failure of a generic
guard is inconclusive. In particular the procedure assumes a
complex-generated input plane, as in BLOCK-RECOVERY.

## Rational witness

Let $L_1=X^4,L_2=X^4+X,H=X^8-2X^3,T=HL_1,P=TL_2$.
Here $H=(X^4+X^2+X)(X^4-X^2-X)+X^4+X^2$.
Take the basis $(L_1,L_2,X^2,H,T,P)$ and w its third dual vector.
For each row below append a last entry one:
$$
\begin{pmatrix}
 -1& 2&-2& 0&-2\\
  1& 1& 1& 1&-1\\
 -2& 1&-2& 1& 1\\
  2&-2& 1& 0&-1\\
  2&-2& 0&-2&-2\\
 -2& 2&-2& 1&-1
\end{pmatrix}.
$$
Use the three successive pairs as factors, with matrices
$Q_j=(fg^t+gf^t)/2$. Set
$Q=(1-t-v)Q_0+tQ_1+vQ_2$. The four cubic minors, obtained by
deleting successive rows, give determinant $-729/16$ in the stated
column order. For $k=L_2$ project (4) by multiplying the tensors and
eliminating old terms in descending order using $P,T,H,X^4,X^2,X$.
The minor F of the resulting three columns with coefficient rows
$3,5,6$ gives
$$
 \det\left([z;zM_t;zM_v]_{\mathrm{last\ three\ columns}}\right)
 =10515029587/15116544 .
$$
This one minor suffices since the rows used in the algorithm span
its three reduced rows. Indeed multiplication followed by old
reduction factors through the projection in `single_head`. Changing
the lift of Q merely translates the shift variable in (4), leaving
the three-row minors unchanged. Scaling k rescales them by a nonzero
constant. All auxiliary matrices are rational on their pivot opens.

Run `python -B check_first.py` with SymPy and assertions enabled.
The [witness script](check_first.py) repeats recovery on the ordinary
echelon basis of this example, which also shows nonvanishing for
the actual basis convention of profile. It checks a pair exchanged
by conjugation. For the usual seed 12 it runs a normal circuit and
changes at products 9 and 6 separately, each with the original
registers and after the dense basis change and reversal. The five
counts are $(1,1,3,3,1)$, $(1,1,3,2,1)$ and $(1,1,2,3,1)$,
respectively.
See the [exact replay](first-triple-replay.txt).
