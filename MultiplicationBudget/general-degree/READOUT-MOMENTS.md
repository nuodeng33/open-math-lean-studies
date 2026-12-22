# Mixed minors of the readouts and separation of real competitors

Use monic centered coordinates and remove the four free final readouts $E=\langle1,X,X^2,X^4\rangle$. The charts are six B and C, seven, and eight **39**. Six A is discussed separately below. For the output $Y$ of degree $n$, put $k=(n+4)/12$ and
$$
 [Y]=(a,b,c)=(Y_{n-2},Y_{n-3},Y_{n-5}-Y_{n-2}Y_{n-3}) .
$$
Use the same three logarithmic drops of any centered monic register at its own leading degree. Write $H,L$ for the octic and quartic of the four-gate prefix and $u=H_6,v=H_5$. Put
$$
           d=(1,u,v,uv),\qquad d_0=d/\|d\|.
$$
The direction formula for the octic alone is in [READOUT-RIGIDITY §2](READOUT-RIGIDITY.md), following the [six-gate matrix calculation](../degree32/function-field-abc/J44N/README.md).

**Results.**

* A linear projection of the normalized maximal minors of the **whole** preterminal space gives the pure tensor $d^{\otimes p}$ for the values $p=3,4,5$ below. The genuine two-register minors already supply $u^2,uv,v^2$. The row transformations depend only on $[Y]$ and the history.
* At a general target of the seven-product problem any subset of at most eight distinct real unlabelled solutions determines a simplex face of the convex hull of the projected normalized four-register tensors. One cannot replace a mixture on eight such competitors by a different probability law on the same fiber with the same mixed minors. This works as well for 39 at eight and, with three in place of eight, for B and C together at six. There is no assumption that such large real fibers occur.
* A prescribed single direction exposes its entire group of terms by a nonnegative linear functional, with an explicit squared-angle loss. At an ordinary degree-44 quotient a matching moment thus removes false balances of **arbitrarily many** lower responses in [SEVEN-COMPETITION](SEVEN-COMPETITION.md). We have not deduced the moment match from the eleven response equations.

## 1. The same four entries in every pivot block

Let $W$ be the space immediately before the last product, modulo $E$. At 39 include the degree-44 product. These are the complete pivot lists in the quotient. Use the two true parallel directions in reduced degrees $24$ and $20$ whenever both occur.

| Chart | $k$ | Pivot degrees in decreasing order | $p=\dim W$ |
|---|---:|---|---:|
| B | 3 | $20,12,8$ | 3 |
| C | 3 | $24,12,8$ | 3 |
| Seven | 4 | $24,20,12,8$ | 4 |
| 39 | 5 | $44,24,20,12,8$ | 5 |

Every monic representative $P_e$ in $W$ at pivot $e$ has
$$
   [P_e]=A[H]+B[L],\qquad
   \begin{array}{c|ccccc}
          e&8&12&20&24&44\\ \hline
          (A,B)&(1,0)&(1,1)&(2,1)&(2,2)&(4,3).
   \end{array}                                                     \tag{1}
$$
Here $[Y]=k[H]+(k-1)[L]$. Use [CUBIC-INVARIANTS §2](CUBIC-INVARIANTS.md) and the exact programs in [CUBIC-LINE §1](CUBIC-LINE.md). The degree-20 difference has the form $MR-NK$ with $[M]=[H]+[L]$, $[R]=[H]$ and $\deg NK\le16$ with coefficient 15 zero. At 24 the product is of two shifted twelves. In B the twenty comes directly from a twelve times an eight. The degree-44 entry follows by the final product at seven. A lower vector has degree at most $e-4$ and a zero at $e-5$, even when its leading coefficient at $e-4$ is nonzero. Thus changing representatives does not affect (1).

Use the block of ordinary coefficients $\mathcal B_e=(e,e-2,e-3,e-5)$. These blocks are disjoint, since the offsets are distinct modulo four. Put
$$
 G=A(k-1)-Bk,\quad r=G/(k-1),\quad q=B/(k-1),\qquad
 \ell=\frac{a-ku}{k-1},\quad j=\frac{b-kv}{k-1}.
$$
In this block $P_e$ has entries
$$
 \left(1,\ ru+qa,\ rv+qb,
  \frac{A}{k}c+\frac{G}{k}\ell j+(ru+qa)(rv+qb)\right).              \tag{2}
$$
Indeed $[L]=(\ell,j,-\ell j)$, and solving the target identity for $[H]$ gives the formula. The two middle linear coefficients equal $r$ and the coefficient of $uv$ in the last entry equals $G(G+k)/(k-1)^2$. For $e=8,12,20,24,44$ the values of $G$ are respectively $k-1,-1,k-2,-2,k-4$. Only the indicated pairs $(e,k)$ in the table are used. Both $G$ and $G+k$ are then nonzero. Thus the linear matrix mapping $d$ to (2) is invertible. Denote its inverse by $C_{e,[Y]}$.

Consequently the columns of a pivot basis, tested by these row blocks in decreasing order and transformed by $C_{e,[Y]}$, are block lower triangular with the **same** four-vector $d$ on the diagonal. Every later column is zero in each earlier block, including the row at drop five.

## 2. Intrinsic minors, including limits

The part of $W$ at pivots at most $e$ is intrinsic to $W$. Select its entire decreasing pivot list, of length $l$. Take one transformed row from each block and form the $l$ by $l$ determinant. As each row runs from 0 to 3, the array is exactly
$$
                              d^{\otimes l}.                         \tag{3}
$$
This follows from triangularity. For a different basis divide by the minor of the monic pivot rows in their fixed order. This removes its common determinant, including sign. In particular input exchanges, reversing the order of the two initially equal product degrees, and adding any allowed lower registers do not affect it. For $l=2$ the flag used is just $\langle T,H\rangle$ modulo $E$. Writing the normalized blocks as $(x,y)$, the plane has the form
$$
             \langle(d,w),(0,d)\rangle,\qquad w\in\mathbb R^4 .
$$
It is invariant under $(x,y)\mapsto(0,x)$. This square-zero operation is fixed for the given target head. It acts on differences of readouts on the plane. Applying it to the target itself need not give a free readout.

For a sequence with convergent target head, keep the decreasing flag in Grassmannians before taking limits, using unit exterior coordinates oriented by the pivot minors. The projection of the unit exterior vector in (3) has the form
$$
                  a_l\, d_0^{\otimes l},\qquad a_l>0 .
$$
Its norm is bounded on compact sets of target heads by boundedness of the row transformations. Pass to subsequences simultaneously in the flags, all $a_l$, and $d_0$. The limiting projections have this same form, with $a_l\ge0$ and a common unit rank-one matrix $d_0$ under reshaping. Limits with first entry zero of $d_0$ are allowed. The square-zero invariance at $l=2$ is closed as well. The projection can disappear if $a_l\to0$. The normalized tensor is then a **retained label** from the sequence, and cannot be recovered by dividing the zero projection. Recomputing the flag from new pivots after taking a limit would not justify (3).

At $l=2$ the normalized tensor is $d_0d_0^t$. Below use $l=2$ at six and $l=4$ at seven and 39. Thus no orientation of a projective direction is needed.

## 3. A simplex face theorem for the ordinary real fibers

In this section generality excludes a fixed proper algebraic subset of targets at each degree. Work with true real solutions, forgetting the exchanges of the two marks and of their input pairs where applicable. For B and C take their union after removing the C exchange. Let $l=2s$ as above and $b_s=(s+1)^2$. Set
$$
     w_s=d_0^{\otimes s},\qquad M_s=w_s w_s^t .
$$
These tensors are a flattening of the normalized array in (3). The vectors $w_s$ span a space of dimension at most $b_s$, since before normalization their entries are exactly the monomials $u^i v^j$ for $0\le i,j\le s$, with repetitions.

**Independence.** Any $b_s$ different unlabelled geometric solutions in the indicated family give independent columns of these monomials at a general target, before normalization. At seven and 39 this follows from the cubic-axis solutions with $uv\ne0$ in [READOUT-RIGIDITY §2](READOUT-RIGIDITY.md). Over the complex numbers the $(n-3)$-rd roots of unity supply distinct solutions with octic entries $(\zeta^2u,\zeta^3v)$. For $s=2$ the exponents $2i+3j$ are
$$
                0,2,3,4,5,6,7,8,10 .
$$
They are distinct and below $n-3$, so the matrix of all evaluations has rank nine by polynomial root counting. Some nine-column minor is nonzero and stays so on continuation of the corresponding regular solutions. Now use the full symmetric groups at [seven](TERMINAL-MONODROMY-44.md) and [39](FOLD-39.md). They send any nine distinct geometric sheets to any other nine over the generic target. Thus all the minors in the nine distinct monomial rows are nonzero there. This reasoning uses no assertion about which permutations are realized by real paths.

For B and C the same reasoning with exponents $0,2,3,5$ first shows that each separate set spans four dimensions at the geometric generic target. For any split of four between the two lists choose independent columns from the first and then complete from the second. The [joint group](../degree32/function-field-abc/JOINT-MONODROMY-15/README.md) acts as the direct product of the symmetric groups on the two unlabelled sets. Hence every selection in that split is independent. In all cases there are only finitely many minors to keep nonzero. These tests descend to an ordinary open set by removing the branch, pole and exceptional sets and the vanishing of the products of the conjugate minors. Real normalization does not affect independence.

**The face and its conditioning.** Fix any nonempty subset $I$ of at most $b_s-1$ real solutions. Let $P_I$ be the orthogonal projector onto the span of their $w_s$. On real competitor matrices the functional
$$
        M\longmapsto\operatorname{tr}((I_{\rm id}-P_I)M)             \tag{4}
$$
is nonnegative and its zeros are precisely the chosen points by independence. These points are affinely independent since their factors are linearly independent. In fact dual vectors to the selected factors extract the individual weights by evaluating the corresponding quadratic forms. This proves the claim including uniqueness of a convex representation on the face. If all real points were selected we allow the entire hull as a face.

For a mixture at nuclear distance at most $\eta$ from the selected face, its mass on other competitors is bounded by
$$
            \eta/\min_{i\notin I}\|(I_{\rm id}-P_I)w_{s,i}\|^2.
$$
The assertion is vacuous if there are no other points. It follows from (4) and the operator norm bound one. The denominator is uniformly positive on compact subsets of the ordinary open locus, by finite continuation and separation. No uniform lower bound is assumed at walls.

## 4. The missing A chart and a common scalar at six

The additional quartic $\phi$ of A has $[Y]/2=[T]+[\phi]$. If $T$ has entries $1,s,t,z$ on $\mathcal B_{12}$, then
$$
       z=2st-\tfrac b2s-\tfrac a2t+\tfrac c2+\tfrac{ab}4 .
$$
For B and C formula (2) instead gives
$$
       z=-2st+bs+at+(c-ab)/3 .
$$
In particular a *single* linear transformation on that block cannot identify both quadrics with one fixed smooth quadric. The two graphs are irreducible with different $st$ coefficients, and the prefix parameters allow a dense set of $(s,t)$ on each at fixed $(a,b,c)$ by solving the three head equations. Moreover in A the octic entries have the additional freedom
$$
                    H_3=z-ut-vs+2uv .
$$
Indeed $L_2=s-u,L_1=t-v$ and $T=HL$. One can prescribe $u,v$ independently while keeping $s,t,z$ fixed, choose $\phi$ by the head, then take any of the remaining register coefficients. This excludes extending the common two-block diagonal formula blindly to A.

There is still an **intrinsic single-direction test** over the full joint A, B, C fiber. Put
$$
               \pi(u)=\frac{(1,u)^t(1,u)}{1+u^2}.
$$
This uses only the octic pivot and its sixth coefficient, since lower readouts cannot change either. In A it is obtained by squaring a single direction. We do not claim it to be a linear projection of the mixed minors in A. For all the other charts the first two rows and columns of the order-two tensor, renormalized to trace one at a finite point, give this same projector.

At a general target, all different unlabelled inverses across the joint six-gate fiber have different $u$. For each chart the regular-axis orbits in READOUT-RIGIDITY already give at least two different $u$ values. The octic coefficient is unchanged by the forgotten exchanges. The full symmetric group on each unlabelled set forces pairwise distinction there, since equality on one pair over the generic field would give equality on every pair. The independent actions between charts exclude equality across any two lists by moving one index at a time. This specializes on a nonempty ordinary open set as above. At seven and 39 this scalar separation is also in [INVERSE-JET](INVERSE-JET.md).

For any finite real $u_*$ and any probability law on such a fiber,
$$
 \operatorname{tr}\left((I_{\rm id}-\pi(u_*))\mathbb E\pi(u)\right)
       =\mathbb E\frac{(u-u_*)^2}{(1+u^2)(1+u_*^2)} .              \tag{5}
$$
Thus matching $\pi(u_*)$ forces a **single** unlabelled inverse if a law exists. The formula still holds for a retained projective limit at $u=\infty$, with contribution $1/(1+u_*^2)$. At an exceptional target it only selects a common scalar, which may leave several programs.

## 5. What this removes in a true divisor comparison

Fix $N$ of degree 56 and the trial $D$ of [SEVEN-COMPETITION §2](SEVEN-COMPETITION.md), in centered monic coordinates. Let $Z=\pi_D N$ be ordinary for the dominant degree-44 problem and for the residue tests, and consider **all** genuine inverses over this same $Z$. Their responses $F_i=(a_i,b_i)$ are independent of the forgotten exchanges. Specifically the match for $\widehat D$ uses the prefix, and the residue solve projects to the same space along the same rows in any basis. Assume
$$
                \sum\lambda_i F_i=0,\qquad
                \sum\lambda_i=1,\quad \lambda_i\ge0.                \tag{6}
$$
Put $u_*=N_{54}-4D_{10}$. The first row gives $\mathbb E u=u_*$ by (8) of SEVEN-COMPETITION. Thus a **single further scalar equality**
$$
        \mathbb E\,m_{11}=u_*^2,                                    \tag{7}
$$
where $m_{11}$ is the entry of the two-register array (3) using the $u$ coordinate in both blocks, forces every positively weighted $u_i$ to equal $u_*$. This follows by variance, since $m_{11}=u^2$. There is only one unlabelled solution at that value, so (6) forces the actual response to vanish. The genuine eighth product of SEVEN-COMPETITION now realizes $N$. Conversely any exact contact satisfying the ordinary guards gives (6) and (7) by a point mass.

Here is a version on a compact set of ordinary data. Let $s>0$ be a common lower bound for the distances between different real $u_i$ at the same $Z$, capped by one. Let $M$ bound all response norms there. These constants exist after restricting to the open set on which all required solutions are finite, the charts are unramified with true guards and the selected residue minors never vanish. Take a mixture with
$$
     \left\|\sum\lambda_iF_i\right\|\le\eta,\qquad
                           \mathbb E (u-u_*)^2\le\eta .
$$
The mass outside $|u-u_*|<s/3$ is at most $9\eta/s^2$. For $\eta<s^2/18$ the interval therefore contains exactly one unlabelled inverse with positive weight. Its response norm is at most $2\eta(1+9M/s^2)$ by the triangle inequality. For small enough $\eta$ this gives an actual approximation with error $O(\eta)$ by SEVEN-COMPETITION (3). A moment tolerance in (7) and a mean tolerance of order $\eta$ also give the assumed variance bound up to a fixed factor. No residue conditioning estimate through a vanishing minor is inferred.

For contrast, the first three entries of (6) alone supply at most first moments and the product $uv$ in the common coordinates. In fact the three matched entries are exactly those in (2) at $e=12,k=4$ using head $[Z]$. If the trial head is on that quadric with transformed direction $(1,u_*,v_*,u_*v_*)$, their balance gives zero covariance. This excludes a nontrivial two-way balance when both coordinates separate the two points. It does **not** imply zero variance. For instance equal weights on $(-1,1),(0,-2),(1,1)$ have both means and product mean zero with strictly positive first variance. The example concerns the head equations alone. The joint data may impose further restrictions. In particular (7) is an additional test, and the availability of the minor on a true space does not by itself impose its average at a tie.

This use of mixed minors concerns the competitors themselves. It makes no assertion that the nearest outputs at a worst target come from programs evaluated at that same target. Such contacts generally lie at different points and can be singular.

## 6. Checks

The [symbolic calculation](readout_moments.py) expands the descending series through order five with independent fourth drops. It checks all fifteen diagonal blocks, the separate A and B/C formulae for the twelve, the two-register minors for an arbitrary off-diagonal block, and the two monomial exponent sets. See [the local run](readout-moments-replay.txt). The ordinary-fiber assertions additionally use the monodromy and regular-axis proofs cited in §§3–4. No numerical fit of a mixture is used.
