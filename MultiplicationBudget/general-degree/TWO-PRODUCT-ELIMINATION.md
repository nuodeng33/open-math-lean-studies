# Eliminating the last two products over the reals

In the [MF-25 model](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-functions-and-stability/MF-25/README.md), fix the space $V$ after the first $m-2$ products. Write
$$
 n=\dim V\le m,\qquad d=\max\deg V,\qquad
 P_j=\mathbb R[X]_{\le j},\quad V_j=V\cap P_j,\quad q_j=\dim V_j .
$$
Use a monic basis in distinct degrees, with all positive-degree vectors vanishing at zero. The input space $\langle1,X\rangle$ is contained in $V$. A readout is any real linear combination. The target $y$ is fixed with $\deg y=r$. All membership tests use the **whole** polynomial, including the required zeros above $r$.

## 1. Three exact alternatives

Write $W=\{f\in V:f(0)=0\}$, so $\dim W=n-1$. In the following tests “direction” means modulo nonzero real scaling. Products of spaces denote linear spans of products.

**Two-product elimination.** The target is attainable from $V$ in at most two further products if and only if at least one of the following tests succeeds.

1. **Parallel products.** For a subspace $U\subseteq W$ of dimension at most two,
   $$
                            y\in V+UV .
   $$
2. **One use of the first product.** For directions $w\in V$ and $F\in W$,
   $$
                            y\in V+wV+wFV .
   $$
   Here $w$ may have a constant term.
3. **Two uses of the first product.** Choose monic $F,G\in W$, of positive degrees $a\ge b$, and $u\in W$. Put $Z=FG+u$. Test
   $$
                        y\in V+ZV+\lambda Z^2
                        \quad\text{for some }\lambda\ne0 .       \tag{1}
   $$
   This is linear feasibility in the readout and $\lambda$. If zero is the only possible coefficient on $Z^2$, the same representation is already covered by test 2.

To prove this, discard a redundant first product or a zero coefficient on the last product by using test 1 if necessary. In the remaining cases the first product can be taken as $FG$ after removal of constants and monic normalization. Classify by how many of the two final inputs have nonzero coefficient on $FG$. With neither, the two products are independent choices from the original space. Their first inputs, after subtracting constants, span a space of dimension at most two. Conversely, a basis of such a space needs at most two products against free readouts.

With just one use, the output has the form
$$
               v+\beta FG+(FG+u_0)w_0
                 =(v-\beta u_0)+(FG+u_0)(w_0+\beta)
$$
with old readouts $v,u_0,w_0$. This is precisely test 2, since $G$ can be an arbitrary old readout with its scalar factor absorbed. A zero $w_0+\beta$ gives an old output. With two uses, normalize one factor to $FG+u_0$ and write the other as $\lambda(FG+u_0)+v_0$. The readout on $FG$ can be absorbed into the second factor and an old readout. Translating the first factor by a constant changes only the linear and constant parts of a quadratic in this factor, so $u_0$ may be taken in $W$. This proves (1). Conversely each display is implemented by at most two products, using $FG$ first in the last two tests.

Membership $y\in\operatorname{im} M$ is a rank condition on $M,[M,y]$. In test 3 use the column list for $V+ZV$. If $Z^2$ belongs to that span, test $y$ in the same span. Otherwise require $y$ in the enlarged span and outside the first. These tests use only polynomial sign conditions after clearing known nonzero denominators. In particular no division by a possibly zero minor is needed. Over the reals one can use the sums of principal minors of the respective Gram matrices to determine ranks.

## 2. Parameter counts and the forced high part

Assume $n\ge3$. Counts here are for a fixed prefix, and refer to additional continuous unknowns. Discrete choices of degrees and nonzero chart coordinates are finite.

* In test 1 extend $U$ to dimension two. The usual coordinate charts on the Grassmannian use $2(n-3)$ scalars. In test 2 use $(n-1)+(n-2)=2n-3$.
* In test 3 a monic factor of degree $a$ with constant removed uses $q_a-2$ scalars. If $r\le2d$, then $a+b\le d$. Otherwise the square term has degree $2(a+b)$, strictly greater than every other term in (1). Hence both $a,b<d$, and the cost is at most
  $$
                      (n-3)+(n-3)+(n-1)=3n-7 .
  $$
* In test 3 if $r>2d$, the only possible degree is
  $$
                     a+b=e=r/2>d,\qquad \lambda=y_r .
  $$
  Odd $r$ excludes this test. For even $r$, let $H$ be the monic degree-$e$ polynomial with all coefficients of degrees at most $d$ set to zero such that $y/y_r-H^2$ has degree at most $e+d$. It exists uniquely by descending comparison from the top. Each new unknown has multiplier two. By (1), $Z-H$ must have degree at most $d$.

  Fix $F$. For every positive pivot $v$ of $V$ with $d-a<v<b$, determine the coordinate on that pivot in $G$ by comparison of $FG$ with $H$ at degree $a+v$, proceeding from the top down. The multiplier is one and lower coordinates make no contribution. Keep only the $q_{d-a}-1$ free positive coordinates at or below $d-a$. Require **all** rows above $d$ to match, including rows not used in the elimination. Together with $F,u$, the cost is at most
  $$
         (q_a-2)+(q_{d-a}-1)+(n-1)=n+q_a+q_{d-a}-4\le3n-6 .
  $$
  If $a=d$, the bound is $2n-3$. Otherwise $q_a,q_{d-a}\le n-1$. These bounds are for exact real outputs, with no genericity assumption.

For comparison, keeping both normalized inputs of the first product and only a projective first input of the last product, eliminating the rest linearly, would leave up to $3n-5$ scalars. For $n=2$, test 1 only needs $U=W$, and the formulas for tests 2 and 3 work with the actual $q_j$ instead of the simplified estimates.

## 3. An alternative elimination by real quadratic forms

Let $\mu:\operatorname{Sym}^2W\to\mathbb R[X]$ take a symmetric matrix $M$ to $w(X)^T M w(X)$, with $w(X)$ the column of a fixed basis of $W$. Write $\iota_+(M),\iota_-(M)$ for its positive and negative inertia indices. A sum of $s$ products of vectors from $W$ is exactly an image under $\mu$ of some matrix with both indices at most $s$. Indeed a product is a difference of two squares by polarization. Conversely diagonalize a symmetric matrix and pair positive and negative squares, padding either list with zeros. This real sign restriction matters even at rank two.

Accordingly test 1 is equivalent to finding a matrix in the affine fiber
$$
                 \mu(M)\equiv y\pmod V,\qquad
                         \iota_\pm(M)\le2.
$$
In test 2 fix only $w$. It is equivalent to
$$
                 w\mu(M)\equiv y\pmod{V+wV},\qquad
                         \iota_\pm(M)\le1 .
$$
All displayed congruences here and below are modulo vector subspaces, not ideals.

For test 3, complete the square. An equivalent alternative in the union of tests, allowing a redundant product if the chosen line is old, is
$$
              y=v+\lambda(Z^2-C^2),\qquad
              Z\in V+FG,\quad F,G\in V,\quad C\in W,\ v\in V. \tag{2}
$$
In this version $\lambda\ne0$, and $F,G$ need not be normalized. In fact replace $Z$ from (1) by $Z+v_0/(2\lambda)$, where $v_0$ is the coefficient readout on $Z$ in (1), and take $C=v_0/(2\lambda)$. Removing the constant in $C$ alters the square only by an old vector. Conversely multiply $Z-C$ and $Z+C$ after the first product. For fixed $Z,\lambda$, (2) becomes **two independent affine-fiber tests**:
$$
 \begin{aligned}
 \mu(M)&\equiv Z \pmod V, &\iota_\pm(M)&\le1,\\
 \mu(N)&\equiv Z^2-y/\lambda \pmod V,
                  &N&\succeq0,\quad\operatorname{rank}N\le1 .
 \end{aligned}                                                     \tag{3}
$$
The second form is positive semidefinite because a single real square is required. These tests can be implemented by solving the linear equations and imposing inertia conditions on the remaining kernel parameters. Their convenience depends on the actual kernels. There is no claim they always use fewer variables than §2.

### A high square determines the entire first test in some ranges

Assume $r>2d$ in (2). Then $Z$ must have degree $e=r/2>d$. Divide both $Z,C$ by the leading coefficient of $Z$, absorbing the square into $\lambda$, so $\lambda=y_r$. Since $e\le2d$, put $s=2d-e\ge0$. Take the monic degree-$e$ polynomial $H_*$ with zero terms through degree $s$ and
$$
                       \deg(y/y_r-H_*^2)\le2d .
$$
This again uses descending comparison. Equation (2) forces $Z=H_*+L$ with $L\in P_s$. Thus only $s+1$ tail coordinates need to be considered before the two tests (3). In fact $Z$ must belong to $V^2$, the span of products from $V$. This is another linear restriction on $L$.

If $P_{2s}\subseteq V$, **all** the tail coordinates can be eliminated. The tests are precisely
$$
 \begin{split}
 \mu(M)&\equiv H_* \pmod V,\qquad \iota_\pm(M)\le1,\\
 \mu(N)&\equiv H_*^2-y/y_r \pmod{V+H_*P_s},
                        \qquad N\succeq0,\quad\operatorname{rank}N\le1 .
 \end{split}                                                       \tag{4}
$$
Indeed $L,L^2\in V$, and the free cross term $2H_*L$ ranges through $H_*P_s$. Conversely choose $L$ to match this cross term. The first test is unchanged by the choice. In particular (4) applies to $e=2d$ and to $e=2d-1$ as soon as $X^2$ is available. The case $r=32,\ d=8$ is an example. Other possible values of $d$ must still be checked separately.

## 4. The first three products and the size of the remaining tests

One may assume all first $m-2$ products are irredundant for an unrestricted reachability test. Drop dependent gates by linear substitution, then pad any shorter prefix to $m-2$ by successive squares of its highest register, before performing at most two final products. This operation is only for reachability. It does not preserve a bound on individual raw weights.

Use the [six real three-product charts](REAL-SIGN-TEST.md#6-reductions-that-can-be-made-before-this-test), each of which uses at most four scalars.

After three products each further input can be normalized by dropping its constant and setting its highest nonzero coordinate in the previous positive-register list to one. This keeps the augmented space unchanged. With $i$ products already computed, the next two lists cost at most $2i$ continuous scalars in finitely many charts. The prefix therefore uses at most $(m-2)(m-3)-2$ scalars. Use a distinct-degree basis for the last two products by finite Gaussian elimination charts with the corresponding nonvanishing guards. Including the prefix, the following bounds count continuous circuit unknowns in the tests of §2. They do not count any auxiliary variables added by a later decision procedure.

| $m$ | Prefix | Parallel | One use | Two uses, $r\le2d$ | Two uses, $r>2d$ |
|---:|---:|---:|---:|---:|---:|
| 6 | 10 | 16 | 19 | 21 | 22 |
| 7 | 18 | 26 | 29 | 32 | 33 |
| 8 | 28 | 38 | 41 | 45 | 46 |
| 9 | 40 | 52 | 55 | 60 | 61 |

Each test is exact over the reals. An empty or nonempty feasible set in one chart does not decide density on its own. Sign-cell arguments for the full union can use the reduced test on each chart. Generic-only sieves can exclude further charts for density, but cannot silently be used in a pointwise membership test.
