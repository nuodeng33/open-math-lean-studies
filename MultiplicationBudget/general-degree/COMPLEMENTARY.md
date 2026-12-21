# Two complementary sets of derivatives in a product recurrence

Work over the reals in the [MF-25 model](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-functions-and-stability/MF-25/README.md), and write $P_j=\mathbb R[X]_{\le j}$. A regular monomial of degree $r$ means a smooth family of outputs in $P_r$ taking the value $X^r$ at some point, with differential onto $P_r$ there. Intermediate degrees may be greater.

Such a family evaluates every polynomial of degree exactly $r$ at the same cost. A nonsingular minor gives a neighborhood of $X^r$. For leading coefficient $v\ne0$ and $s\to+\infty$, the normalized target $p(sX)/(v s^r)$ tends to $X^r$. Undo the two scalings for a sufficiently large finite $s$.

We give two ways to use one more product per block of $h$ coefficients. They only require two complementary subspaces, one shifted by a power, to span all residues modulo $X^h$. In particular

* for every $m\ge1$ there is a regular monomial at degree $m(m+1)/2$.
* the [seven-product seed](SEVEN-42.md) gives a regular monomial at degree $42+35k$ with $18+k$ products. This improves on the triangular number for every budget from 31 through 38.

These are finite-budget constructions. They do not claim optimality. All free readouts in the statements are smooth in the original controls and require no additional product.

## 1. A difference of two consecutive outputs

Fix positive integers $b<h$. After $q$ products let $B\in P_b$ and $A\in P_h$ be readouts taking values $X^b$ and $X^h$ at the center. Suppose $dB$ is onto with right inverse $J$. Assume $dA\,J$ is divisible by $X^{h-b}$, and suppose
$$
                     I+kX^{b-h}dA\,J
$$
is invertible on $P_b$ for a given integer $k\ge1$. The condition is automatic if $A$ is fixed. Suppose lists giving free readouts in $P_{h-1}$ and $P_{h-b-1}$ span, at the center, spaces $W,U$ satisfying
$$
                        W+X^bU=P_{h-1}.                        \tag{1}
$$
By restricting the lists we may take a direct sum, and use linearly independent bases at the center. Denote the second summand by $E=X^bU$.

**Difference theorem.** The following $k$ products give a regular monomial of degree $b+kh$:
$$
 Z_0=0,\quad Z_i=(A+U_i)(Z_{i-1}+B)+W_i,\qquad
                              Z_k-Z_{k-1}.                    \tag{2}
$$
Here $U_i,W_i$ are arbitrary combinations of the respective lists with independent coefficients initialized at zero, separately for each $i$.

Indeed $\deg Z_i\le b+ih$. With the new controls zero the final output is identically $A^kB$, giving $X^{kh}P_b$ in the old directions by the assumed invertibility. At the center put $L=X^h$ and $S_i=1+\cdots+L^{i-1}$. Then $Z_{i-1}+B=X^b S_i$. Each new $W_i$ direction contributes its polynomial multiplied by
$$
                  (L-1)L^{k-i-1}\quad(i<k),\qquad 1\quad(i=k).
$$
These $k$ polynomials in $L$ form a basis through degree $k-1$.
Each new $U_i$ direction contributes the corresponding element of $E$ multiplied by
$$
                  L^{k-1}-L^{k-i-1}\quad(i<k),\qquad S_k\quad(i=k).
$$
The first $k-1$ span the subspace vanishing at $L=1$ and $S_k(1)=k\ne0$. Hence the new directions give exactly the $k$ full blocks $L^j P_{h-1}$, $0\le j<k$. Together the directions fill the entire target.

**Elementary application.** Take $b=a,\ h=2a$, where $a\ge1$. Compute $X^2,\ldots,X^a$, then $A=X^{2a}$ by squaring, using $a$ products in all. Take $B$ freely in $P_a$ with center $X^a$, and $U=W=P_{a-1}$. Equation (1) holds. With $m=a+k$ products the degree is
$$
              a(2k+1)=a(2m+1-2a).
$$
Choosing $a=\lceil m/2\rceil$ for $m\ge2$ gives $m(m+1)/2$. For $m=1$ degree one is immediate.

## 2. Reusing a higher seed

Now assume instead that $Y\in P_r$ is a regular monomial of degree $r=h+b$, with differential right inverse $J$, and $A\in P_h,B\in P_b$ have the same center values as before. They can depend on the seed. Continue to assume (1), with the same degree bounds and direct-sum convention. At the center on $P_r$ put
$$
 K=X^b dA\,J,\quad N=X^h dB\,J,\quad S=I-K-N .
$$
Write $\ell v$ for terms of $v$ below degree $h$ and $Hv=(v-\ell v)/X^h\in P_b$. Let $\Pi:P_{h-1}\to E$ be projection along $W$.

**Seed theorem.** Use $k\ge1$ further products
$$
 Y_0=Y,\qquad Y_i=(A+U_i)(Y_{i-1}+B)-Y+W_i .                    \tag{3}
$$
Here it is the original $Y$ which is subtracted each time. A sufficient condition for a regular monomial of degree $r+kh$ is invertibility on $P_r$ of
$$
                 I+kK-HS+\Pi\big(k\ell+(k-1)H\big)S.            \tag{4}
$$
The projections in (4) use the ordinary inclusions of the low-degree spaces. The fixed subtraction is free because $Y$ remains available.

Indeed $Y_i=X^{r+ih}$ at the center, and the degree bound holds throughout the family. For old direction $Jv$ and new directions $e_i=X^b dU_i\in E,\ w_i=dW_i\in W$, the derivative is
$$
 X^{kh}\left(v+kKv+\sum_i e_i\right)
      +\sum_{i=1}^k X^{(k-i)h}(e_i+w_i-Sv).
$$
Consider its kernel. Comparing successive low blocks gives
$$
 e_i+w_i=\ell Sv+{\bf1}_{i<k}HSv .
$$
The block starting at $kh$ gives $v+kKv+\sum_i e_i-HSv=0$. Indeed the term indexed by $i=1$ contributes its part of degrees at least $h$ to this block, and no other term of the sum can reach it because $h+b<2h$. Project the low equations to $E$ and sum. This gives (4) applied to $v$, so all directions vanish. The map is square since its domain has dimension $r+1+kh$.

**A sufficient condition.** If $I+kK$ is invertible and $K,N$ vanish on $P_{h-1}$, the highest block gives $(I+kK)v=HSv-\sum_i e_i\in P_{h-1}$. Since $I+kK$ fixes this subspace pointwise, $v\in P_{h-1}$. Now $HSv=0$ and the low equations give $v+k\Pi v=0$, hence $v=0$.

## 3. A block of 35 from the degree-42 seed

Use the notation of [SEVEN-42](SEVEN-42.md). In this section $A,B$ refer to the two multipliers in (3). Use its output $Y$ and the eight available registers
$$
                  \mathcal R=(1,X,X^2,C,T,D,P,Q).
$$
The [residue calculation](RESIDUE-EXTENSION.md) proves that at the certified point $T=X^6$, and for $v=dY$ the first variation of $T$ is
$$
                 dT\,Jv=(v_{41}X^5+(v_{39}-a v_{40})X^3)/7,    \tag{5}
$$
where $a$ is the seed's quartic parameter and $v_j=[X^j]v$.

All eight registers have degree at most 24 throughout the chart. Put $R_0=X^{36}dT\,J$. Formula (5) gives
$$
                     \det(I+cR_0)=(1+c/7)^2 .
$$

Use $h=35,\ b=7$. Write $Z_j$ for a register whose value at the center is $X^j$. After the seven seed products prepare
$$
 \begin{array}{ll}
 Z_3=X^2X,& B=Z_7=XT,\\
 Z_{12}=T^2,& Z_{15}=Z_{12}Z_3,\\
 Z_{21}=Z_{15}T,& Z_{23}=Z_{21}X^2,\\
 Z_j=X Z_{j-1}\quad(24\le j\le27), & A=Z_{12}Z_{23}.
 \end{array}
$$
These are eleven products in total, including $B$ and $A=X^5T^5$. Thus $K=5R_0,\ N=R_0$, so both vanish on $P_{34}$, and the sufficient condition applies.

Use $\mathcal R$ together with all ten $Z_j$ for both lists. They have degrees at most 27. At the center, the pure powers in the lists together with their shifts by seven leave precisely rows $4,5,11,16,17,18,20,29$ below 35. The columns $C,X^7 C$ supply 4 and 11 since powers 3 and 10 are already present. On the remaining ordered rows $5,16,17,18,20,29$, the columns
$$
                       D,P,Q,X^7D,X^7P,X^7Q
$$
give a determinant whose product with $10^{15}$ lies strictly between $-486825722889$ and $-486825722888$, by [the interval checker](complementary_35_minor.py). This gives (1) at the certified point. Consequently for $m\ge18$ we obtain $42+35(m-18)$ as an exact degree, taking the original seed if $m=18$. The excess over $m(m+1)/2$ is $(-m^2+69m-1176)/2$, positive for $31\le m\le38$ and equal to 7 at $m=34,35$.

## 4. Finite checks

Both scripts use only Python 3.9+ and the 45 seed integers parsed from [seven_42.py](seven_42.py). Run each with assertions enabled. If needed, supply the path to the seed script as its sole argument.

[complementary_35_minor.py](complementary_35_minor.py) verifies the interval inequality used in §3 from the certified seed box. Intervals have integer endpoints in units of $2^{-200}$. Addition and sign reversal are exact. Multiplication takes all four endpoint products and rounds outward. Shifts by seven use $XT=X^7$ at the certified point. [complementary_35_checks.py](complementary_35_checks.py) independently tests (2) and (3) by forward differentiation and row reduction modulo $998244353$. It uses the unmodified rational center of the seed box for the latter checks, with $k=1,2,4$. These modular checks are supplementary. The center of the box need not satisfy the 43 exact monomial equations. The proof at the true real root uses (5) and the interval minor. [Reproduction log](complementary-replay.txt).
