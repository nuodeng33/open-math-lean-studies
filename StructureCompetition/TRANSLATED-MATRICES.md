# When positive mixtures at large translations force a common support

For $\Pi_N=\mathbb R[X]_{\le N}$ let $T(t)$ represent
$f(X)\mapsto f(X+t)$ in the ordinary monomial basis $e_i$.
We identify a symmetric matrix with a symmetric tensor in the two
coefficient indices, so its translate is $A(t)=T(t)AT(t)^t$.

Suppose $A_1,\ldots,A_m$ are symmetric matrices and
$$
                 A_i(t)\succeq-O(t^{-\kappa}) I\quad(t\to+\infty)
                                                                    \tag{1}
$$
for some $\kappa>0$. The constants and starting times may depend
on the individual matrices. The original matrices need not be
positive semidefinite. For example take the two-dimensional
diagonal matrix with entries $-1,1$ in ascending order. After
translation its trace is $t^2$, its determinant stays $-1$
and its least eigenvalue is asymptotic to $-t^{-2}$.

**Theorem.** Suppose $A=\sum_i A_i$ has range $W$ of dimension $k$.

* If $k=0$ then every $A_i=0$.
* For $k\ge1$ and $\kappa>2k$ every $A_i$ is zero on
  $W^\perp\times W^\perp$. In particular its rank is at most
  $2k$.
* For $\kappa>4k-2$ every $A_i$ is positive semidefinite and
  has range in $W$. For $k=1$ this says that for $\kappa>2$
  the summands are nonnegative multiples of one rank-one matrix.
  The strict inequality for rank one is sharp.

There is no algebraic assumption on the source of these matrices.
The [application to joint program families](../MultiplicationBudget/general-degree/MOMENT-ASCENT.md)
uses (1) for matrices of outputs at inputs that need not themselves
be attainable. We do not need to sample, separate, or label their
possible inverses.

## 1. Positivity for a matrix of small rank

For any nonzero matrix $B$ of rank $a$ satisfying (1),
$$
                    \kappa>2(a-1)\quad\Longrightarrow\quad
                             B\succeq0 .                           \tag{2}
$$
Take a basis of its range consisting of monic polynomials
$p_l$ of distinct degrees $d_l$. Put their columns into $P$ and
write $B=PHP^t$ with $H$ symmetric.
The first $a$ rows of $T(t)P$ have the form
$$
       \operatorname{diag}(t^{-j})_{0\le j<a}
          \left(\left[\binom{d_l}j\right]_{j,l}+O(t^{-1})\right)
                            \operatorname{diag}(t^{d_l})_l .
$$
The middle matrix is invertible for large $t$ by polynomial
interpolation. The inverse of this whole square matrix has norm
$O(t^{a-1})$. Applying that inverse by congruence to the corresponding
principal block of (1) gives $H\succeq0$ in the limit. In fact the
power $a-1$ can be lowered to $a-1-\min_l d_l$ here.

If $A=0$ in the theorem, (1) bounds all $A_i(t)$ above and below
by constants times $t^{-\kappa}I$. Since their entries are
polynomials they vanish identically. Henceforth let $k>0$.

## 2. Detecting the highest remaining total degree

Take monic polynomials spanning $W$ with distinct leading degrees in
a set $D$ of size $k$. If $k=N+1$ the assertion about the
orthogonal complement is automatic. Otherwise use the coordinate
complement $U=\langle e_i:i\notin D\rangle$ of $W$.
For each $j=k,\ldots,N$ there is a unique moving row
$$
        L_j(t)=e_j^t-\sum_{a=0}^{k-1} c_{ja}(t)t^{a-j} e_a^t
$$
annihilating $T(t)W$ for large $t$. Indeed the coefficients solve
the interpolation system in §1 after diagonal rescaling.
Each $c_{ja}(t)$ has a finite limit with error $O(t^{-1})$, and
$$
        L_j(t)T(t)e_i
             = t^{i-j}\big(B_j(i)+O(t^{-1})\big),\qquad
        B_j(z)=\binom zj-\sum_{a=0}^{k-1} c_{ja}(\infty)\binom za .
                                                                    \tag{3}
$$
Here $\binom za$ denotes a polynomial in $z$. Each $B_j$ vanishes
on $D$ and has degree $j$. Therefore if $P_D(z)=\prod_{d\in D}(z-d)$,
the quotients $B_j/P_D$ have successive degrees $j-k$ with nonzero
leading coefficients. In particular $B_k$ is a nonzero constant
times $P_D$.

On the orthogonal complement of $T(t)W$ the sum of the translated
forms restricts to zero. By (1) each restriction thus has norm
$O(t^{-\kappa})$. The rows $L_j(t)$ are bounded, so for each summand
$B$,
$$
                L_k(t)B(t)L_j(t)^t=O(t^{-\kappa}).                 \tag{4}
$$
Write $B$ in the basis of $W$ and $U$ by congruence. Only the
$U,U$ coefficient block $H=(H_{i l})_{i,l\notin D}$ can contribute
to (4). Suppose $H\ne0$ and take the largest $h=i+l$ with
$H_{il}\ne0$. Let $\mathcal I$ be the set of indices $l$ on
this antidiagonal whose entry is nonzero, and let $a=|\mathcal I|$.
Then $a\le\min(h+1,N+1-k)$. For $j=k,\ldots,k+a-1$, multiply
(4) by $t^{-h+k+j}$. The resulting bound tends to zero when
$\kappa>2k$ since $k+j-h\le2k$. From (3) we obtain
$$
             \sum_{l\in\mathcal I} B_k(h-l) H_{h-l,l} B_j(l)=0 .
$$
Divide the interpolation columns by the nonzero $P_D(l)$.
Their evaluation matrix for degrees $0,\ldots,a-1$ is
nonsingular. Since also $B_k(h-l)\ne0$, every entry on that
antidiagonal is zero, a contradiction.

Thus $H=0$. Equivalently the bilinear form $B$ vanishes on
$W^\perp\times W^\perp$. Its rank is at most $2k$ since each
term now has at least one factor in $W$. For $\kappa>4k-2$ apply
(2) to each nonzero summand. Positivity and vanishing on
$W^\perp$ then imply the range assertion.

For sharpness at rank one, in the initial diagonal example add the
positive matrix $e_0e_0^t$. The sum is $e_1e_1^t$, and (1) holds
with $\kappa=2$ although one summand is indefinite.

## 3. Closed families and the limits of the conclusion

The conclusion is unchanged for a finite positive measure over
matrices if their entries and the constants in (1) are integrable
and the starting time is uniform. To check this apply the theorem
to the integrals over a measurable subset and its complement.
For the positivity conclusion, every such partial integral is
positive semidefinite and supported on $W$, hence so are almost
all the matrices, by testing a countable dense set of vectors.
The same argument with a basis of $W^\perp$ treats the bilinear
conclusion.

An application to singular limits must still control the constants
in (1) or eliminate the singular parameters first. Also, the
theorem does not force any two exact directions in $W$ to use the
same computation. The coherence obtained here concerns support of
the **entire mixture**.
