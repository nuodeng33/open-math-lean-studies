# Real centers, extra gates and what a local rank certificate gives

The [weighted lifting theorem](WEIGHTED-LIFTS.md) permits a change of circuit and gives a sublinear cost. This note gives additional tests for using the **same** circuit or appending a prescribed number of products. The [residue extension](RESIDUE-EXTENSION.md) treats reuse across different target degrees. An obstruction for a fixed family of programs does not bound the largest degree for **all** programs of that budget. Work throughout with real coefficients and unrestricted linear combinations.

## 1. A center criterion that allows extra products

Let a smooth real family of $m$-product programs give polynomials $F_\theta$ in $P_d=\mathbb R[X]_{\le d}$ on its parameter manifold. Higher intermediate degrees are allowed, provided all terms above $d$ cancel identically there. Suppose on a neighborhood of $\theta_*$ one can compute any member of $R\subset P_d$, a fixed linear subspace, by another $k$ products using the available registers. If
$$
 F_{\theta_*}-X^d\in R,\qquad
             \mathrm d F_{\theta_*}(T_{\theta_*})+R=P_d,
$$
every degree-$d$ real target is computed exactly at cost $m+k$. Indeed the quotient map to $P_d/R$ is locally onto at the class of $X^d$. For any $p$ of degree d with leading coefficient $u\ne0$, apply this to $p(sX)/(us^d)$ for large $s$, add the required element of R, and undo the input and output scalings. For monic families just replace $P_d$ by the tangent space $P_{d-1}$ and require $R\subset P_{d-1}$.

For example, if $X^2$ is available, one further product permits $R=P_3$. The test with $R=0$ is exactly the real monomial certificate used at degrees [30](../README.md) and [42](SEVEN-42.md). In the latter case two 24-degree products with the same leading square give a difference of degree at most 18 for all local parameters. Thus the seven-gate chart lands in degree at most 42 even before selecting the certified point. Two particular source coordinates can be frozen, leaving all 43 coefficients adjustable independently.

A weighted count cautions against treating this criterion as automatic. Suppose a monic chart has d independent scalar parameters $z_j$ of positive integer weights $w_j$, and coefficients $F_i$ below degree d satisfy $F_i(s^w z)=s^{d-i}F_i(z)$. At any nonzero preimage of the monomial, the tangent vector $(w_jz_j)$ is nonzero and lies in the derivative kernel. At the origin only variables with weight $d-i$ can contribute to row $i$. In particular, if any such weight is missing, no preimage of $X^d$ can be regular, even if the chart has full rank at other points. Positive-dimensional generic fibers can accommodate the scaling direction.

## 2. A paired-factor criterion with one more product

Suppose a real family can simultaneously produce two degree-$d$ polynomials $P,Q$ and then multiply them, at total cost $m$. It suffices that the joint image contain a neighborhood of the following single pair. Take the monic complex polynomial $A_*$ with the d upper half-plane roots of $X^{2d}+1$, and take
$$
      (P_*,Q_*)=(\Re(e^{i\pi/4}A_*),\Im(e^{i\pi/4}A_*)).
$$
Then all degree-$2d$ real targets can be computed at cost $m+1$. For a monic $p$, the polynomials $p(sX)/s^{2d}+1$ tend to $X^{2d}+1$. Their upper half-plane factors exist and approach $A_*$ by simplicity of the limiting roots. After the same phase rotation the real and imaginary parts of the rotated factor give a pair in the joint image. Hence
$$
         p(sX)/s^{2d}+1=P^2+Q^2=(P-Q)^2+2PQ.
$$
The extra product computes the square. The final subtraction and the scalings are free. Neighborhood containment in the joint **closure** instead gives same-degree Euclidean density.

A sufficient condition for exact evaluation is that the two parts of the program can simultaneously produce any two degree-d polynomials with distinct real roots. Indeed $P_*,Q_*$ have nonzero leading coefficients. Along the real line a continuous argument of $e^{i\pi/4}A_*$ increases strictly by $d\pi$: each upper half-plane root contributes a positive derivative with integral $\pi$. The endpoint arguments are $\pi/4$ modulo $\pi$. Each real or imaginary component therefore has d distinct real zeros. This property is open.

For illustration, take $N=2^h\ge8$ and a fixed balanced binary tree forming the product of N independent monic real linear factors. Allow all intermediate registers in the final linear readout. The map has full coefficient rank at a product with distinct roots, by the Lagrange basis of derivatives and the output scaling. But the leading three monic coefficients of every degree-N output still come from a product of real linear factors, since all earlier registers have degree at most $N/2$. Writing $a_i$ for these coefficients,
$$
           a_{N-2}\le (N-1)a_{N-1}^2/(2N)
$$
by Cauchy–Schwarz on the roots. Thus $X^N$ is on the boundary and even arbitrary independent corrections from $P_{N-3}$ cannot restore density in this particular chart. Allowing reuse of the two halves restores exact coverage with a single extra gate by the paired-factor criterion.

## 3. The limitation of a local argument, even with reused registers

Suppose a full-rank open neighborhood of an m-gate real chart is all that is given. Keep its original registers, allow arbitrary input substitution $X\mapsto aX+b$, and append k products with completely free weights and a free final readout. Put
$$
  q=2+2k(m+2)+k(k-1)+(m+k+2).
$$
If $q<d+1$, some smaller full-rank neighborhood necessarily fails to cover a nonempty open set of degree-d targets, even densely. This includes extensions with unrestricted intermediate degrees and cancellations.

Indeed write the first $d+1$ extended coefficients as $f_\theta(z)$ where $z$ is the list of the $q$ new scalars. At a fixed $\theta$ these coefficients are polynomial in $z$ of uniformly bounded degree $D$, depending continuously on $\theta$. Choose $N$ so large that
$$
              \binom{d+1+N}{N}>\binom{q+DN}{q}.
$$
List the coefficient vectors of $f_\theta^\alpha$ for $|\alpha|\le N$ as columns in the monomial basis through degree $DN$ in $z$. Choose a point $\theta_0$ of maximum matrix rank in the given neighborhood. Fix a nonzero maximal minor there. The rank is constant nearby. Solve for a column outside those pivot columns as their linear combination using this minor. The resulting dependence gives a polynomial $H_\theta$ in the target with continuous coefficients near $\theta_0$, with one coefficient equal to 1 and with $H_\theta(f_\theta(z))=0$ identically. Choose a degree-$d$ target where $H_{\theta_0}$ is nonzero. Continuity gives a product neighborhood on which $H_\theta$ is always nonzero, so even the closure of all extended images from the smaller parameter neighborhood misses an open ball. This includes all choices of the new weights, bounded or unbounded.

For $d\sim m^2$ the strict inequality holds even for $k\le(\sqrt2-1-\epsilon)m$, with any fixed $\epsilon>0$ and m large. For unconstrained polynomial parameter charts one can also parametrize a small closed box around the chosen point by the product of unit circles, using one real coordinate of each circle, to obtain a whole restricted algebraic family with the same limitation. These restrictions on the original weights are essential to this argument. It does not address an extension theorem that can choose the global family or change the entire program.

## 4. Filling a derivative defect by products initially equal to zero

Keep the smooth family $F_\theta\in P_d$ on a neighborhood as in §1. Suppose $X^d$ has a real preimage on that manifold and let $S\subset P_d$ be the image of the differential there. Let $A,B$ be spaces spanned by smoothly varying lists of available polynomials $a_i,b_j$, taken independent in each list at the center. Require that their products $a_i b_j$ have degree at most d throughout a source neighborhood. Other intermediate degrees are unrestricted. For $\ell\in S^\perp$ form the matrix
$$
                    M_\ell=(\ell(a_i b_j))_{ij}
$$
at the center. For $j\ge0$ let $Z_j$ be the locus of $[\ell]\in\mathbb P(S^\perp)$ with matrix rank j. Suppose every nonempty such locus satisfies
$$
                        \dim Z_j<k j .
$$
Real semialgebraic dimensions suffice.

Then $k$ further gates give exact coverage at degree d. Indeed the bad $k$-tuples in $B^k$ for which a nonzero $\ell$ satisfies $M_\ell v_u=0$ simultaneously have dimension at most
$k\dim B+\max_j(\dim Z_j-kj)$, strictly less than $k\dim B$.
Choose a tuple outside this set, meaning fixed scalar coordinates on the list of $b_j$. Append
$$
                \sum_{u=1}^k v_u\,\left(\sum_i t_{ui} a_i\right)
$$
to the output, with fresh coefficients $t_{ui}$ initialized to zero. This leaves the old derivative columns unchanged. Its new columns, together with S, span $P_d$ by the choice of tuple. Apply §1 with zero correction space to the new program.

In particular if the defect is $q=\operatorname{codim} S$ and every nonzero normal gives rank at least q, one extra gate suffices. This condition concerns an actual preimage of the monomial. Algebraic dominance at unrelated points does not imply the rank inequalities.
