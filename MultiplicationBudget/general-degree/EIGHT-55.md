# Every degree-55 real polynomial can be evaluated with eight products

**Theorem.** There is a single real wiring with eight nonscalar
products which evaluates every polynomial of exact degree 55. The
weights can even be chosen real analytically on the set where the
leading coefficient is nonzero. The degree-55 monomial has a regular
real preimage. Consequently
$$
              55\le d_{\rm ex}(8)\le d_{\mathbb R}(8)
                        \le d_{\rm alg}(8)=56.
$$
The upper bound is the [independent history bound](SYNTHESIS.md).
Whether degree 56 is dense is left open. We use no monotonicity
in the requested degree and draw no conclusion about the minimum
cost of any individual polynomial.

The proof has two independent contraction checks. One uses only
integer arithmetic on actual gate parameters. The other uses a
different coordinate system on the fourth register and interval
reverse differentiation, with an exact rational check of every
Jacobian entry at its center. Either check suffices.

## 1. A reusable real transition for two equal heads

Suppose the old space has a monic top T of degree h and second
pivot k. Put $M=T+U$ with U lower. Take L monic of degree k and
take F and G of degrees at most k, all in the old space. Compute
the following two products, using $c>0$ and $l=\sqrt c$:
$$
 A_\pm=(M\pm l L-F\mp l G)(M\pm l L+F\pm l G).
$$
The available span then includes
$$
 P=(A_++A_-)/2=M^2-F^2+c(L^2-G^2),\qquad
 D=(A_+-A_-)/(4l)=ML-FG .                                         \tag{1}
$$
The right sides describe coefficient identities. They cost just
the two products on the preceding line. The degrees of P and D
are $2h$ and $h+k$ respectively. In particular the lower pivot
can be used without solving for the order of the original pair.

Conversely, two monic products of old degree-h factors whose
difference has degree $h+k$ can always be put in this form.
Write each as the square of its mean minus the square of its
half-difference. The means are monic of degree h and must differ
in degree k since the half-differences have degree at most k.
Order them so that their difference has positive leading
coefficient $2l$. Take M as their average, L as their difference
divided by $2l$, and apply the same two operations to the two
half-differences to get F and G. This proves (1) in both
directions. Constants in the factors can be removed first
modulo the old space.

Under the weighted substitution $f(X)\mapsto s^d f(X/s)$ at
its indicated head d, with $s>0$, the spacing l acquires the
factor $s^{h-k}$. Thus in a dilation-stable family one can fix
$c=1$ when seeking a regular monomial by spending one spare
parameter. More precisely at a monomial solution the dilation
tangent is in the kernel of the output derivative, and its
component on c is $2(h-k)c\ne0$. Restricting to the slice leaves
the image of that derivative unchanged. This explains the choice
of this transition one degree below the algebraic boundary. A
full-rank point away from the monomial alone would not suffice.

## 2. The eight products and all 55 coordinates

For a list B write $[i:j]_B$ for the linear combination of B
with successive parameters $z_i,\ldots,z_{j-1}$, indexing from
zero. Put $(t,a,c,d,b,u,v)=z_{0..6}$. Here c is a local variable
of the fourth gate. The spacing in (1) is fixed at one.

The first four products give
$$
 \begin{aligned}
 S&=X^2,\qquad Q=S(S+tX),\\
 R&=X(Q+(a+t^2)S)-tQ=X^5+aX^3,\\
 H_0&=(R+cQ+uX)(R+dQ+bS+vX),\\
 H&=H_0-(H_0)_5 R-(H_0)_4 Q-(H_0)_2 S .
 \end{aligned}
$$
Here $(H_0)_i$ is just a scalar coefficient of the prescribed
register. This stripping is a free linear operation. Set
$W=(R,Q,S,X)$ and $V=(H,R,Q,S,X)$. The fifth product and the
inputs of the next two are
$$
 \begin{aligned}
 T&=(H+[7:11]_W)(R+[11:14]_{(Q,S,X)}),\\
 M&=T+[14:19]_V,\qquad L=H+[29:33]_W,\\
 F&=[19:24]_V,\qquad G=[24:29]_V .
 \end{aligned}
$$
Use (1) at $h=15,k=10,l=1$ for products six and seven. Product
eight and the readout are
$$
 \mathcal Y(z)=(P+[33:40]_{(D,T,V)})(D+[40:46]_{(T,V)})
                       +[46:55]_{(P,D,T,V,1)} .                    \tag{2}
$$
A nested list denotes concatenation. All parameter choices give
a monic polynomial of degree exactly 55. The positive pivots in
creation order are $1,2,4,5,10,15,30,25,55$. The two equal-head
products themselves have degree 30. In particular no higher
coefficient is discarded when reading the 55 rows
$\Phi(z)=((\mathcal Y(z))_i)_{0\le i<55}$.

## 3. An integer certificate on (2)

Use the maximum norm and its induced row-sum matrix norm.
With the dyadic center z constructed in [eight55.py](eight55.py)
and $B=z+[-2^{-40},2^{-40}]^{55}$ the [integer replay](eight55-replay.txt)
certifies a fixed dyadic matrix A with
$$
 \|A\|_\infty<2^{18},\qquad
 \|A\Phi(z)\|_\infty<2^{-160},\qquad
 \sup_{w\in B}\|I-A\,d\Phi(w)\|_\infty<1/4 .                       \tag{3}
$$
In particular every $\|y\|_\infty\le2^{-59}$ has a unique preimage
in B. Indeed $w\mapsto w-A(\Phi(w)-y)$ has Lipschitz constant
at most $1/4$ there by integration on line segments. Its displacement
at z is bounded by $2^{-160}+2^{-41}$. Adding $2^{-42}$ still
leaves it strictly inside the box. The fixed point theorem applies,
and the last inequality in (3) implies both A and each Jacobian
are invertible. Thus the fixed point solves the actual equations,
with invertible derivative. Uniqueness here is only in the stated
box.

To reproduce, run `python -B eight55.py` with Python 3.10 or later.
No additional packages are required. The 55 signed integers in
the script represent the initial proposal in units of $10^{-16}$.
Round down to the grid with denominator $U=2^{224}$ and use two
steps of `refine` to propose the center. [The checker](dyadic_chart.py)
computes an approximate inverse by integer Gauss–Jordan operations
and checks (3) independently of the accuracy of those proposals.
A pair $(c,r)$ encloses $(c+[-r,r])/U$. Multiplying by $(d,s)$,
write $cd=qU+e$ with $0\le e<U$. The new center numerator q
needs radius numerator at most
$$
               \left\lceil(e+|c|s+|d|r+rs)/U\right\rceil.
$$
All additions are exact, and first derivatives use the product
rule with the same enclosures. Coefficient lists are multiplied by
full convolution. The highest coefficient is checked separately.
The final products with A use denominator $U^2$ and integer sums
of absolute radii. The three integers printed in the replay have
denominators $U,U^2,U^2$ respectively.

## 4. Independent check through a real factorization

An alternative chart uses $t,a$ as before but takes
$$
      H=X^{10}+h_9X^9+h_8X^8+h_7X^7+h_6X^6+h_3X^3
$$
directly, in the order shown. The condition for a real fourth
product modulo the old space is
$$
                    \Delta=h_9^2-4h_8+4th_9+8a\ge0 .              \tag{4}
$$
For necessity both factors must be monic quintics after normalization.
Write them as $R+cQ+b_1 S+uX$ and $R+dQ+b_2 S+vX$.
Comparing the two highest free coefficients gives
$c+d=h_9$, $cd=h_8-2a-th_9$. Conversely choose those two real
roots and put $A_1=a+tc,\ A_2=a+td$. Then
$$
 b_1+b_2=\beta=h_7-c A_2-d A_1,\qquad
 u+v=h_6-c b_2-d b_1-A_1 A_2 .
$$
With this sum fixed the reduced cubic coefficient is affine
in u. Its slope is $\beta-2b_1+(c-d)(a+t^2)$. Choose
$b_1=(\beta-1+(c-d)(a+t^2))/2$ and solve for u with unit slope.
This includes a repeated root. On $\Delta>0$ the choice can be
made analytic. This chart allows both quadratic coefficients in
the factors, whereas §2 fixes one of them to zero.

Run `python -B eight55_arb.py` with python-flint and assertions enabled.
The [second script](eight55_arb.py) shares no differentiation or
interval code with §3. It uses the embedded center divided by
$2^{63}$, 260-bit Arb enclosures, and reverse differentiation.
At the center it verifies the fourth gate in the quadratic
extension of the rationals and reconstructs both degree-30
products directly. For every input coordinate it checks the
derivative by exact rational interpolation at offsets 0 through
14. Indeed the polynomial in these auxiliary parameters has
total degree at most 14. T has parameter degree at most four,
P and D at most eight and six, and the two last inputs at most
eight and six. The interpolation points need not themselves pass
the sign guard, since the derivative is of the polynomial chart.

On a box of radius $2^{-26}$ this [independent replay](eight55-arb-replay.txt)
gives $\Delta>6$ and, in the notation of (3), respective bounds
$12500,2^{-49},3/5$. It uses the exact midpoints of an interval
inverse at its own center for A. Since
$$
              2^{-49}+12500\cdot 2^{-41}+(3/5)2^{-26}<2^{-26},
$$
the same proof gives the larger target box of radius $2^{-41}$
in this chart.

## 5. All real targets of exact degree 55

Divide by the leading coefficient. If the resulting polynomial
is $X^{55}+\sum_{i=0}^{54} y_iX^i$, put
$s=2^{-59}/(1+\sum y_i^2)$. The normalized polynomial
$s^{55}p(X/s)$ has each lower coefficient bounded by
$2^{-59}$ in absolute value. Use §3, then substitute $sX$
and undo the output scaling. Input and output rescaling are free.
The local analytic inverses at the solutions agree wherever the
scaled targets overlap, by uniqueness inside the box and strict
inclusion in its interior. This proves the analytic selection
assertion. The method works with either certificate and requires
no limiting circuit at the requested target.

This is a computer-assisted classical proof. No end-to-end Lean
check is claimed.
