# A second derivative test for any starting circuit, and an integer center

All readouts are real linear combinations in the MF-25 model. Let
$P_j=\mathbb R[X]_{\le j}$. A regular monic point above $X^r$
gives exact evaluation of all real polynomials of degree r by the
input and output scalings in [MIXED-HORNER](MIXED-HORNER.md).
The two arguments here can be read separately. The first allows
an arbitrary initial program and readouts. The second gives a direct
integer point without a limiting argument.

## 1. A general second derivative test

Let $F:\mathbb R^n\to\mathbb R^a$ be smooth near zero, $F(0)=0$.
Write $J=DF(0)$, $H=D^2F(0)$ and $K=\ker J$. Suppose $v\in K$ satisfies
$$
       H[v,v]\in\operatorname{im}J,\qquad
       \operatorname{im}J+H[v,K]=\mathbb R^a.                       \tag{1}
$$
Then F has regular zeros arbitrarily close to zero.

Indeed set
$$
     G_\varepsilon(x,y)=
       \varepsilon^{-2}F(\varepsilon y+\varepsilon^2 x),\qquad y\in K .
$$
Taylor's formula with integral remainder extends this smoothly to
$G_0=Jx+H[y,y]/2$. At $y=v$ choose x to cancel the second term.
The differential in $(x,y)$ is onto by (1). The implicit function
theorem, applied after fixing complementary variables, gives regular
zeros for all sufficiently small $\varepsilon\ne0$. The chain rule
gives regularity for F at the corresponding points. Equivalently,
the center used before taking the implicit correction has output
error $O(\varepsilon^3)$. This test is local on a smooth parameter
manifold as well, by using a coordinate chart.

## 2. Applying the test to an arbitrary initial space

After q products let U be a smooth monic readout of degree h with
center value $U_*=X^h$. Let W be the span at the center of smooth
readouts in $P_{h-1}$, including the constant 1. Suppose
$$
 \begin{aligned}
   \operatorname{im}dU+W&=P_{h-1},\\
   W+LW&=\mathbb R[X]/(X^h)\quad\text{after reduction},\\
   L&\in W,\qquad L^2\in W+X^h W .
 \end{aligned}                                                     \tag{2}
$$
The last inclusion is an identity of polynomials at the center.
For every $k\ge0$ another k products give a regular monic point
above $X^{h(k+1)}$.

Use identity (1) of MIXED-HORNER, with constant parameters
$\lambda_i=1$, and allow fresh W combinations in every multiplier
and addend. Thus the family takes the form
$$
   Z_0=U+b_0+[w_0],\qquad
   Z_i=(U-\lambda_i-[u_i])Z_{i-1}+b_i+[w_i],
$$
where the brackets have zero coefficients at the center, and $b_i$
are the constants of that identity. All expressions are degree bounded
by $h(i+1)$ at step i. Apply (1) here to the $h(k+1)$ coefficients
of $Z_k-X^{h(k+1)}$ below its leading one.

At the center put $\phi_i=(X^h-1)^{k-i}$, $0\le i\le k$.
The image of the differential contains
$$
         X^{kh}\operatorname{im}dU+\sum_{i=0}^k\phi_i W .             \tag{3}
$$
Indeed varying the seed alone differentiates the identity $U^{k+1}$,
and the scalar $k+1$ is nonzero. The brackets give the other
directions directly. The sum over i is also $\sum_{i=0}^k X^{hi}W$.

For any $R\in W$ and $a\in\mathbb R^k$, vary $[u_i]$ by $R a_i$
and $[w_i]$ by $R\,Db_i(\lambda)[a]$. This gives a kernel vector
$D(R,a)$ by differentiating the polynomial identity for $U^{k+1}$.
Put $\theta=\mathbf1$ and $v=D(L,\theta)$. Comparing two first
variations with the identity at $\lambda+tL\theta+sRa$ gives
$$
      H[v,D(R,a)]=-LR\sum_{i=1}^k D^2 b_i(\lambda)[\theta,a]\phi_i .
                                                                    \tag{4}
$$
In fact the addends in the actual family omit the mixed terms of
the $b_i$, while the multipliers are affine in $\lambda$.
The $i=0$ second derivative vanishes. All these differentiations
keep the seed fixed.

For $R=L$ the right side of (4) lies in (3) by $L^2\in W+X^hW$
and $X^h\phi_i=\phi_{i-1}+\phi_i$ for $i\ge1$. The matrix in
(4) as a function of a is upper triangular, of diagonal
$i\binom{k+1}{i}$ for $i=1,\ldots,k$, by MIXED-HORNER §1.
Thus (4) supplies all $X^{hj}LW$ for $0\le j<k$.
Together with (3) these fill the target. Work upward in blocks of
width h, using the residue condition to fill each block modulo
higher ones. The last block is covered by the first condition in (2).
This proves (1) and the lift, including when the initial program
is regular only after its linear readout is varied. For $k=0$ just
use the initial readout.

There is a dimension restriction for this particular test. Replace
L by $N=L-L(0)$, which preserves all hypotheses in (2). If N is
nonzero and $N^2$ is nonzero in the residue ring, then
$W\cap NW$ contains the independent classes of $N,N^2$ since
their lowest powers are distinct. If $N^2=0$ and N is nonzero,
then $N\in W\cap NW$ and multiplication by N on W has a nonzero
kernel. In both cases $h\le2\dim W-2$. In the nonconstant case
$\dim W\le q+1$ because U itself has degree h. Thus $h\le2q$.
For constant L the residue test simply requires $W=P_{h-1}$.

## 3. An explicit integer point with $h=2q$

Fix integers $c\ge1,\ k\ge0$. Prepare all powers through
$t=X^c$ using $c-1$ products. With one more product set
$$
  U=t(t+[\beta]),\qquad A=U-t,\qquad
  [w]=\sum_{\ell=0}^{c-1} w_\ell X^\ell .
$$
At zero controls this gives $U_*=t^2$ and $A_*=t^2-t$.
Taking $W=P_c$ and $L=t$ satisfies (2). The following independent
construction gives the exact center and its determinant explicitly.

In the identity
$$
             t^{2k+2}=\sum_{j=0}^{k+1}(f_j+t g_j)(t^2-t)^j           \tag{5}
$$
one has $g_{k+1}=0$, $f_{k+1}=1$, and
$g_j=\binom{2k+1-j}{j}$ for $0\le j\le k$.
Indeed the powers of t satisfy $t^{n+2}=t^{n+1}+(t^2-t)t^n$.
The coefficient of t in their expansion in the basis $1,t$ over
$\mathbb Z[t^2-t]$ has initial polynomials $0,1$ and the displayed
binomial coefficients follow by Pascal's identity. This also
computes all the integer $f_j$.

Use k additional products
$$
 \begin{aligned}
 Z_0 &= A+f_k+t g_k+[w_0],\\
 Z_i &= (A+[v_i])Z_{i-1}+f_{k-i}+t g_{k-i}+[w_i],
                    \qquad 1\le i\le k .
 \end{aligned}                                                       \tag{6}
$$
At the origin of all $2c(k+1)$ free coefficients this gives
$X^{2c(k+1)}$ by (5). The output is monic of this degree everywhere.

The differential splits by powers $X^\ell$, $0\le\ell<c$,
times polynomials in t. In each such group remove the common
$X^\ell$ and use the target basis $A_*^j,t A_*^j$ for
$0\le j\le k$. This basis is unit triangular by degree.

* The $w_i$ columns give precisely $A_*^{k-i}$.
* The $v_i$ column is $Z_{i-1}^* A_*^{k-i}$. Its t part begins
  with $t g_{k+1-i} A_*^{k-i}$ and stops at $t g_k A_*^{k-1}$.
  Thus the k columns supply all t directions below $t A_*^k$.
* The $\beta$ column differentiates the polynomial in (5) with
  respect to its base $A_*$, holding t fixed, and multiplies by t.
  Its highest term is $(k+1)t A_*^k$. The other terms have smaller
  degree in t because $g_{k+1}=0$.

The absolute determinant of the full monic chart at zero is therefore
$$
        \left((k+1)\prod_{j=1}^k \binom{2k+1-j}{j}\right)^c .         \tag{7}
$$
This proves directly the regular monomial degree $2c(k+1)$ with
$c+k$ products, attaining $h=2q$ in (2). It gives a second realization
of the bound in MIXED-HORNER. The optional [horner_seed.py](horner_seed.py)
checks (7) and the mixed directions in (4) on the original products. [Replay](horner-seed-replay.txt).
