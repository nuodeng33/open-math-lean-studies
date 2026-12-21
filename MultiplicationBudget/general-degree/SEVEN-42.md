# Exact evaluation at degree 42 with seven products

In the real straight-line model of [MF-25](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-functions-and-stability/MF-25/README.md), every real polynomial of degree exactly 42 is an output with at most seven nonscalar multiplications. In particular
$$
                         d(7)\ge 42 .
$$
The argument uses a neighborhood of the monomial, as in the [degree-30 result](../README.md). Here two degree-24 products share the same degree-12 term in both factors. Their difference supplies a degree-18 register at no further multiplication cost. The certificate below uses a full, untruncated polynomial product at every gate.

## 1. Chart

Use 45 real parameters $p_0,\ldots,p_{44}$, indexed from zero. For any ordered list $B=(B_0,\ldots,B_{k-1})$ write
$$
                  L_i(B)=\sum_{j=0}^{k-1}p_{i+j}B_j .
$$
Put $a=p_0,\ b=p_1,\ c=p_2$. The first three products give $X^2$ and
$$
 C=X^4+aX^3,\qquad T=X^6+bX^5+cX^3 .
$$
Indeed $C=X^2(X^2+aX)$. For $t=b-a$ and $v=c+a^2t$,
$$
             T=(C+vX)(X^2+tX)-atC-tvX^2 .
$$
Set $A=(X,X^2,C)$, $B=(X,X^2,C,T)$ and $H=(1,X,X^2,C,T)$.
In the following formulas each difference $u^2-v^2$ is computed as a **single** product $(u-v)(u+v)$.

The fourth product is
$$
                     D_0=(T+L_3(A))^2-L_6(A)^2.
$$
Reduce $D_0$ by the monic members of $H$, in order $T,C,X^2,X,1$. For each member $h$, subtract the current coefficient of degree $\deg h$ times $h$. Call the result $D$ and put $W=(1,X,X^2,C,T,D)$. The polynomial $D$ is monic of degree 12, and the reduction takes only free linear combinations.

The fifth and sixth products are
$$
  P=(D+L_9(B))^2-L_{13}(B)^2,\qquad
  Q=(D+L_{17}(B))^2-L_{21}(B)^2 .
$$
Write $Z=Q-P$. Its degree is at most 18 since $D^2$ cancels and every perturbation of $D$ has degree at most 6. Finally put
$$
 \begin{aligned}
  F&=P+p_{25}Z+L_{27}(W),\\
  G&=p_{26}Z+L_{33}(W),\\
  Y&=F G+L_{39}(W).
 \end{aligned}
$$
This costs one further product. The chart $p\mapsto Y$ is polynomial in all parameters and has output degree at most 42 everywhere. In particular no conditions have to be imposed on coefficients above 42.

## 2. Integer interval certificate

Run [seven_42.py](seven_42.py) with Python 3, keeping assertions enabled. It uses the standard library only. The 45 integers in `SEED` give a center after division by $2^{120}$. Fix $p_8,p_{26}$ there. Write $z$ for the remaining 43 coordinates in order of increasing index, $z_0$ for their center and $f(z)$ for the 43 coefficients of $Y$ in order of increasing degree, minus the corresponding coefficients of $X^{42}$.

Take the closed sup-norm cube of radius $2^{-60}$ about $z_0$. The checker constructs an approximate inverse $R$, then verifies bounds on the grid $2^{-160}\mathbb Z$ as follows
$$
 \sup_z\|I-RDf(z)\|_\infty<2^{-10},
          \qquad \|R f(z_0)\|_\infty<2^{-70}.
$$
The matrix norm is the maximum absolute row sum. Every interval product uses the extremal endpoint products and rounds outward. Each column of the derivative is obtained by simultaneous interval evaluation of the value and its first variation, using the product rule. The removal of powers above 18 in $Z$ uses the polynomial identity from §1, so their derivatives vanish as well. The only floating-point operation in the proof procedure is the proposal of the preconditioner. Its entries are then fixed to dyadic rationals, and the verification works for any proposal passing the same tests.

Now $z\mapsto z-Rf(z)$ is a contraction on this cube and maps it into itself, since the displacement from the center is bounded by $2^{-70}+2^{-10}2^{-60}<2^{-60}$. The first estimate also implies that $RDf(z)$ is invertible, so both square factors are invertible. Hence the fixed point has $f(z)=0$ and nonsingular derivative.

### Independent reverse calculation

Run `python -B seven_reverse.py`. The [second checker](seven_reverse.py)
reads only the seed integers from the forward implementation. It rebuilds
the seven actual products starting with $X$, keeps the full coefficient
convolution through degree 48, and differentiates in reverse order on a
scalar computation graph. The coefficients above 42 are zero by the
identity for $Z$ in §1. Inclusion of zero in their enclosures is a check
on the implementation and is not used to infer that identity.

For each scalar it uses an integer center and radius with denominator
$S=2^{224}$. Let $M$ be the integer matrix of derivative centers and $B$
an integer matrix with $BM=D I$, $D>0$, verified by exact multiplication.
Taking $R=SB/D$, the row sums of the integer radii, multiplied by
$|B|/D$, bound the norm of $I-RDf$. Multiplying the residual center by
$B$ and adding the radii with $|B|$ gives the second estimate.
The bounds at the same cube are $2^{-32}$ and $2^{-121}$ respectively.
[Independent log](seven-reverse-replay.txt) · [Forward log](seven-replay.txt)

## 3. From the monomial to every real target of the same degree

By the real inverse function theorem the chart image contains an open coefficient neighborhood of $X^{42}$ in the full 43-dimensional space. If $p$ has degree 42 and leading coefficient $u\ne0$, the polynomials $p(sX)/(u s^{42})$ tend to $X^{42}$ as $s\to+\infty$. For some finite $s$ the normalized target therefore has a seven-product evaluation. Substitution $X\mapsto X/s$ and scaling the result by $u s^{42}$ are free. This proves the exact assertion, without claiming a decision at larger degrees.
