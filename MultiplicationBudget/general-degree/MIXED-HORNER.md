# A singular Horner limit with a regular real lift

In the real model of MF-25 take integers $c\ge1,\ k\ge0$ and put
$D=c(k+1)$. With $c+k$ nonscalar products one family has a regular
monic point over $X^{2D}$. All products stay within degree $2D$.
Consequently **every real polynomial of exactly degree $2D$** can
be evaluated. Choosing $c$ nearest to $(m+1)/2$ and $k=m-c$ gives
$$
                 d_{\rm ex}(m)\ \ge\
                 \left\lfloor\frac{(m+1)^2}{2}\right\rfloor
                     \qquad(m\ge1).
$$
The gain over $m(m+1)/2$ is $\lfloor(m+1)/2\rfloor$. The proof is
uniform and needs no numerical root or degree-specific rank certificate.
The asymptotic bound in [GENERAL-FLAT](GENERAL-FLAT.md) is eventually
larger. This result is a construction at the displayed degrees and
makes no assertion of optimality.

## 0. A general real lifting criterion at the given budget

Let $T=X^2$ be computed within the budget of a family. Suppose a
polynomial perturbation of its weights gives monic outputs of degree
$2D$ of the form
$$
          X^{2D}+E(a,b,\varepsilon)(T)
                  +\varepsilon X O(a,b,\varepsilon)(T)
$$
with both coefficient vectors of length D polynomial in the controls
and the perturbation. In particular this holds if all odd input
injections are multiplied by $\varepsilon$ and all outputs are monic
of the specified exact degree. At zero perturbation write
$E=F(a)$ and $O=L(a)b$ where L is a matrix. This linearity holds
when b collects the first-order injections, with no other uses of b.

Suppose $F(a_*)=0$, its differential is onto, and for some real
$b_*\in\ker L(a_*)$ one has
$$
      \operatorname{im} L(a_*)+
      \{(dL(a_*)[v])b_*:v\in\ker dF(a_*)\}=\mathbb R^D.           \tag{0}
$$
Then every degree-$2D$ real polynomial is exactly evaluable at the
same budget. In fact the derivative of $(E,O)$ at zero perturbation
is onto by first filling its even part and then using (0) on the
kernel. The implicit function theorem preserves a regular zero after
fixing a sufficiently small nonzero perturbation. The odd row scaling
is now invertible. The [monomial test](WEIGHTED-LIFTS.md) finishes.
One may restrict b to an affine slice through $b_*$ if the remaining
directions still suffice. The kernel term in (0) is a mixed derivative
of the original coefficients, and can provide directions missing from
the direct odd variations.

This criterion requires information at a specific point of the even
program and its first odd variation. In particular the existence of a
full-dimensional image at an unrelated point alone is not its hypothesis.
The remainder of this note constructs these data in every budget.

## 1. An identity with a triangular second derivative

Let $U$ be an indeterminate and $\lambda=(\lambda_1,\ldots,\lambda_k)$.
Set $b_0=\sum_i\lambda_i$ and
$$
 b_i=h_{i+1}(\lambda_i,\ldots,\lambda_k),\qquad 1\le i\le k,
$$
where $h_j$ is the sum of all monomials of degree j in the listed
variables, each with coefficient one. Then
$$
          Z_0=U+b_0,\qquad Z_i=(U-\lambda_i)Z_{i-1}+b_i
          \quad\Longrightarrow\quad Z_k=U^{k+1}.                    \tag{1}
$$
Indeed $Z_i$ is the polynomial quotient of $U^{k+1}$ by
$\prod_{j>i}(U-\lambda_j)$. Expanding at infinity gives
$Z_i=\sum_{a=0}^{i+1}U^{i+1-a}h_a(\lambda_{i+1},\ldots,\lambda_k)$.
Dividing this by $U-\lambda_i$ has remainder $b_i$.

Write $\phi_i(U)=\prod_{j>i}(U-\lambda_j)$ for $0\le i\le k$.
These monic polynomials have degrees $k-i$. From now on evaluate
derivatives at $\lambda=\mathbf1$, with $\theta=\mathbf1$. The map
$$
              u\longmapsto
           \big(D^2 b_i[\theta,u]\big)_{1\le i\le k}               \tag{2}
$$
is invertible. Its matrix is upper triangular, and diagonal entry i
is $i\,\partial_{\lambda_i}b_i(\mathbf1)>0$ by homogeneity.
Also $D^2 b_0=0$. This is the only nontrivial rank calculation.

## 2. The actual products and the rescaled map

Put $T=X^2$ and $U=T^c$. Use c products to compute
$$
 P_0=1,\qquad P_j=T P_{j-1}+\varepsilon X\beta_j
                                      \quad(1\le j\le c).
$$
For $j=1$ this means computing $X^2$ and adding the term displayed,
so T remains available by a linear combination. Thus
$P_c=U+\varepsilon X\sum_{j=1}^c\beta_jT^{c-j}$. For any
$c$-vector w write $[w]=\sum_{\ell=0}^{c-1} w_\ell P_\ell$.

Use k further products, with fixed constants
$a_i=Db_i(\mathbf1)[\theta]$, to give the output $Y_k$:
$$
 \begin{aligned}
 Y_0&=P_c+[w_0]+\varepsilon X a_0 ,\\
 Y_i&=(P_c-[v_i]-\varepsilon X\theta_i)Y_{i-1}
                         +[w_i]+\varepsilon X a_i,\quad 1\le i\le k .
 \end{aligned}                                                     \tag{3}
$$
All entries of $\beta$, $w_0,\ldots,w_k$, $v_1,\ldots,v_k$ are
free real parameters, $2D$ in total. The small real scalar
$\varepsilon$ is separate. For all values of the parameters $Y_i$
is monic of degree $2c(i+1)$.

At $\varepsilon=0$ all outputs are even. Thus there are polynomial
maps of the parameters and $\varepsilon$ giving
$$
             Y_k=U^{k+1}+E(T)+\varepsilon X O(T),
                        \qquad E,O\in\mathbb R[T]_{<D}.             \tag{4}
$$
Even terms of the residual give E. Divide its odd coefficients by
$\varepsilon$ to obtain O with its polynomial extension at zero.
Equivalently O at zero is the coefficient of $\varepsilon X$ in
the first-order expansion. The rescaling is applied to the coefficient
map only.

Use the center
$$
        \beta=0,\qquad v_i=\lambda_i e_0,\qquad
             w_i=b_i(\lambda)e_0,\qquad \lambda=\theta=\mathbf1,
$$
where $e_\ell$ is the coordinate vector for $P_\ell$. At this point
and $\varepsilon=0$ we have $(E,O)=(0,0)$. For E this follows
from (1). For O it follows by applying (1) with
$\lambda+\varepsilon X\theta$ through first order in $\varepsilon$.

## 3. Why all $2D$ columns are obtained

We compute the differential of the extended map $(E,O)$ at this
center with $\varepsilon=0$.

* Variations of $w_{i,\ell}$ give $T^\ell\phi_i(U)$ in E.
  For $0\le\ell<c$ and $0\le i\le k$ these form a basis through
  degree $D-1$ by their distinct leading exponents.
* Variations in $\beta$ have zero E component. Their O component is
  $$(k+1)U^k\sum_{j=1}^c \delta\beta_j T^{c-j}.$$
  Indeed the brackets at the center use only $P_0=1$. Variation
  of $P_c$ differentiates (1) in U, and its interaction with the
  fixed first-order terms in (3) starts at second order. These are
  all powers at degrees $ck,\ldots,D-1$.
* For each fixed $\ell<c$ and each $u\in\mathbb R^k$ take the
  following joint variation:
  $$
             \delta v_i=u_i e_\ell,\qquad
             \delta w_i=Db_i(\lambda)[u]e_\ell .
  $$
  Its E component is zero by differentiating (1) in direction
  $T^\ell u$. Its O component is
  $$
               -T^\ell\sum_{i=1}^k
                   D^2b_i(\lambda)[\theta,u]\phi_i(U).              \tag{5}
  $$
  To see this, substitute $\lambda+\varepsilon X\theta+
  tT^\ell u$ into (1) and compare with (3) modulo
  $(\varepsilon^2,t^2)$, keeping the mixed term. The multipliers
  agree. The addend at step i in (3) omits exactly
  $\varepsilon t X T^\ell D^2b_i[\theta,u]$. It propagates with
  the zero-order multiplier $\phi_i(U)$. The complete identity
  has zero mixed variation, proving (5). The index 0 makes no
  contribution because $b_0$ is linear.

By (2), these last directions span the other $ck$ coefficients
of O. Thus the full differential is invertible. In fact the absolute
determinant of the rescaled system at zero perturbation is
$$
                 \left((k+1)\prod_{i=1}^k
                              i\binom{k+1}{i}\right)^c .             \tag{6}
$$
The joint variations differ from the v columns by a shear using only
w columns. All the polynomial bases above are unit triangular after
ordering by degree. Finally
$\partial_{\lambda_i} b_i(\mathbf1)=(i+1)\binom{k+1}{i+1}/(k-i+1)
=\binom{k+1}{i}$ by symmetry and homogeneity. This proves (6), also
when the product is empty.

## 4. Returning to the original budget

The implicit function theorem gives for every sufficiently small
real $\varepsilon$ a nearby parameter vector with $E=O=0$ and
invertible differential of $(E,O)$ in the free parameters. Choose
a fixed nonzero such $\varepsilon$. Multiplying the odd rows by
$\varepsilon$ preserves rank. This gives a regular monomial point
of the unscaled program (3) with the claimed number of products.
No evaluation at a zero divisor or extraction of a limit is needed
for a target polynomial.

The inverse function theorem gives a neighborhood of $X^{2D}$ in
the monic slice. For a real polynomial p of degree $2D$ and leading
coefficient $v\ne0$, take $p(sX)/(v s^{2D})$ with sufficiently
large positive s. Undo both scalings using free linear combinations.

The optional [mixed_horner.py](mixed_horner.py) checks the rescaled
first variations from (3) over a finite field for several choices of
$c,k$, including the determinant in (6) up to sign.
[Replay](mixed-horner-replay.txt). The proof is independent of the checks.
