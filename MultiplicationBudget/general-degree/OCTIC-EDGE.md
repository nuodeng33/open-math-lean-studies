# Real coverage of the entire octic and sextic plane at 44

Let $Y$ be monic centered of degree 44. Use the genuine seven-product
[polar chart](CUBIC-LINE.md). Write $E=\langle1,X,X^2,X^4\rangle$,
$I=\{3\}\cup\{5,\ldots,42\}$ and $w_i=44-i$. Define
$$
 \rho=\max(|Y_8|^{1/36},|Y_6|^{1/38}),\qquad \eta=2^{-81}.
$$

**Theorem.** There is a regular real program whenever
$$
    \rho>0,\qquad |Y_i|\le\eta \rho^{w_i}\quad(i\in I\setminus\{8,6\}).
                                                               \tag{1}
$$
In particular every $X^{44}+sX^8+aX^6+E$ is attainable,
including the origin by the monomial chain. For arbitrary
fixed other entries, every sufficiently large pair is regular
with no restriction on the relative rates of the two terms.
The conclusion along variable directions does not follow by
taking a union of the individual [line tails](ALL-LINES.md).

## 1. A uniform interval test

It suffices to treat the square boundary $\max(|s|,|a|)=1$
and perturb its target entries by at most $\eta$ in maximum norm.
Indeed pass to $\rho^{-44}Y(\rho X)$ and restore $E$ freely.
The regular solutions persist under these invertible changes.
Parametrize the boundary by
$$
(s,a)=(1,t),\ (2-t,1),\ (-1,4-t),\ (t-6,-1)
$$
on the four successive intervals with ends $-1,1,3,5,7$.
Let $y$ denote the 43-vector with only these two specified entries
possibly nonzero. The chart $\Phi$ records all coefficients from
degree 0 through 42. Although the [evaluation code](seven_cubic_reverse.py)
uses genuine products with $\sqrt\kappa$ and division by $4\sqrt\kappa$,
on $\kappa>0$ the two linear combinations are identically
$$
       A=M^2-N^2+\kappa(R^2-K^2),\qquad B=MR-NK .
$$
In the 43 coordinates $T,M,N,K$ have total degree at most two,
$R$ degree at most one. Thus $A,B$ have degrees at most five
and four, and so do the two terminal factors. In particular
$\deg\Phi\le9$ and $\deg D\Phi\le8$. The leading degree 44 and
zero next term are identities before any numerical checks.

The [seed table](octic-edge-seeds.txt) partitions $[-1,7]$ into
closed subintervals, each given by two endpoints in eighths, an
interpolation length $p$, and 43 initial coordinates in units of
$10^{-17}$. The [verifier](octic_edge.py) checks that the intervals
join exactly and do not cross corners. On one interval use an affine
parameter $q\in[-1,1]$. At the $p$ roots of the Chebyshev polynomial
$T_p$, point Newton proposals provide dyadic vectors and approximate
inverse matrices. Let $z(q),B_0(q)$ be their exact interpolants of
degree at most $p-1$. The initial proposals do not have to be accurate
for the following implication. The code encloses these polynomials
via the discrete cosine formula and verifies
$$
     \kappa(z(q))>2^{-32}
$$
by subtracting the absolute sum of the nonconstant Chebyshev
coefficients from the constant coefficient, using $|T_i|\le1$.

Put $r=2^{-48}$ and $m=10(p-1)+1$. For **every fixed** displacement
$\|v\|_\infty\le r$ the following three expressions are polynomials
in $q$ of degree less than $m$:
$$
 B_0,\quad B_0(\Phi(z)-y),\quad I-B_0D\Phi(z+v).
$$
Here $\kappa$ stays positive throughout the boxes. At **every**
root of $T_m$, 224-bit Arb interval arithmetic bounds the three
maximum norms respectively by
$$
                          2^{26},\quad 2^{-57},\quad 2^{-8}.
$$
Matrix norms are maximum absolute row sums. Each row is compared
to its threshold separately. The last check includes the entire
box for $v$ at once. The evaluation routine subtracts the cubic
reference vector, so the checker adds it back before subtracting $y$.

For a polynomial $P$ of degree below $m$ with values in any of
these normed spaces,
$$
 \sup_{[-1,1]}\|P\|
       \le\sqrt{2m-1}\max_{T_m(q)=0}\|P(q)\| .
$$
For a scalar, expand in $1,\sqrt2 T_1,\ldots,\sqrt2 T_{m-1}$,
orthonormal for the uniform distribution on those nodes by the
finite cosine sum. The coefficient Euclidean norm is the node
root mean square. Apply Cauchy–Schwarz and use $|T_i|\le1$.
Apply the scalar argument to each norm-one linear functional
for the vector and matrix versions. Thus the node checks are
bounds on full intervals, with no assumption about numerical
interpolation error or consistency of inverses across intervals.

Since $2m-1<64^2$, the uniform bounds become $2^{32},2^{-51},1/4$.
For any allowed perturbation $e$, the map
$$
       x\longmapsto x-B_0(q)(\Phi(x)-y(q)-e)
$$
is a contraction into the interior of the box about $z(q)$,
since $2^{-51}+2^{32}\eta+r/4<r$. Both $B_0$ and the actual
derivative are invertible by the defect bound. This proves (1).
The solution is analytic in the parameters near each closed piece.
There is no claim that adjacent pieces use the same real inverse.
Run `python -B octic_edge.py` with python-flint and assertions
enabled. [Full replay](octic-edge-replay.txt).

## 2. Every possible escape is confined to one plane of directions

Fix the 35 high entries $h=(Y_i:7\le i\le42,\ i\ne8)$.
Bounds below are uniform for $h$ in compact sets. Put
$(s,a,b,c_0)=(Y_8,Y_6,Y_5,Y_3)$. Every point outside the
regular image, including the boundary of any genuine open gap,
satisfies
$$
 \begin{split}
   |s|&\le C(1+|b|^{36/39}+|c_0|^{36/41}),\\
   |a|&\le C(1+|b|^{38/39}+|c_0|^{38/41}).
 \end{split}                                                    \tag{2}
$$
Indeed (1) would apply for any larger $\rho$ than the maximum of
$(|Y_i|/\eta)^{1/w_i}$ over the other active entries.
Consequently an unbounded exceptional sequence has normalized
directions confined to $s=a=0$. On every affine two-plane in
these four entries on which projection to $(s,a)$ is invertible,
the entire exception is bounded. This includes arbitrary affine
motion of the two lower terms. In particular the map to $(b,c_0)$
is proper on the closed nonregular set at fixed $h$.

For the rank-one readout formulation change the last entry to
$c=(3c_0+Y_{41}a+Y_{42}b-3Cs)/7$ with
$C=Y_{39}/4-Y_{42}Y_{41}/6$, as in [readout rigidity](READOUT-RIGIDITY.md).
The estimates still force $s,a=o(\|(s,a,b,c)\|)$ at infinity.
All limiting directions are now on the **single** linear plane of
matrices with first row zero. In the compactification by the graphs
of $M=\left(\begin{smallmatrix}s&a\\b&c\end{smallmatrix}\right)$
in $U\oplus V$, every unbounded exceptional limit contains the
second output axis $f_2$. Indeed the exterior coordinates of
$(e_1+s f_1+b f_2)\wedge(e_2+a f_1+c f_2)$ without $f_2$
are $1,s,a$, negligible compared to the largest coordinate.
This gives the conclusion even if $\det M$ dominates or cancels.

No complement of a single inverse branch was used as a gap
in this argument. Every regular solution is realized by the stated
budget. Preventing these escapes neither decides whether the
remaining open gap is empty nor proves a [cost implication](TYPICAL-COST.md).
