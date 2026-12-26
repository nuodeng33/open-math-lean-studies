# TR-19 structural formulas and fixed dictionaries

Independent AI source review of the Lean 4.37.1 package, 2026-12-26. I had no implementation role. I checked all 274 file hashes against `sources.sha256`, whose SHA-256 is `f8d455fcc0bb079cfb389360cc78511be1a98fa9aa7e73ec47d0028cec7bf5cb`.

## Conclusion

I found no discrepancy between the structural claims and their proofs under the stated hypotheses. `Model.lean` matches TR-19's real multilinear contraction, maximum absolute value on unit inputs and minimum ratio over nonzero tensors. Normalization identifies $M=1/\tau^2$ with maximal squared Frobenius norm on the spectral unit ball. The structural formulas cover specific families. The general claim also depends on the arithmetic branch.

## Three modes and sharpness

For $2\le a\le b\le c$, `Small.exact_xor` gives $M=\#\{(i,j)\mid 0\le i<a,\ 0\le j<b,\ i\mathbin{\mathrm{xor}}j<c\}$ when $a\le4$ or $c\le8$. I traced the block witnesses, diagonal slice bounds, parity losses and exceptional pair estimates. `Small.diagonalize` uses `StructureCompetition.BinaryMode.orthogonal_image_basis`. I independently checked the 4,096 octonion polarization identities. Enumerating the 84 sorted triples with sides 2 through 8 gave 59 full counts, 19 additional cases covered by the binomial parity test and six exceptional cases.

For `Small.periodic` I checked all 308 choices of $2\le a\le8$ and $0\le r\le t\le8$ with $r<8$. All 262 satisfying `regular` passed the residue test. Here $r=b\bmod 8$ and $t=\min(8,r+c-b)$. For example, $(5,10,11)$ misses this test.

For odd $p\ge3$ and $k>0$, the cap $M(k,p,p)\le k(p-1)+1$ is sharp exactly when $k\le\max(\rho(p-1),\rho(p+1))$. I followed the full slice through `BinaryMode.odd_classification`, `defect_identity` and `exceptional_slices`. The transverse defect has a fixed axis or a linear isometric lift. Restriction or completion gives Clifford generators in dimension $p-1$ or $p+1$. I checked the four successive halvings in `Clifford.sixteen_fold` and the converse Hurwitz constructions. Independently rebuilding signed permutation matrices for $1\le k\le24$ at the basic dimension and three times that dimension confirmed the polarized Gram identities and paired block masses. The unrestricted XOR formula would fail at $(10,15,15)$, where the count is 141 and the neighbor threshold is 9, forcing $M<141$.

## Higher orders and competition

For the same $k,p$ and any positive prefix $L$ of product $P$, `tau_odd_reduction_iff` gives $M(L,k,p,p)=P(k(p-1)+1)$ exactly when the neighbor criterion holds and $M(L,k)=P$. I checked saturation at every unit prefix, the reverse trace argument, consistent signs in `Reduction.lifted` and the paired converse. For instance, $M(2,3,3)=5<6$ forces $M(2,3,3,3,3)<42$ even though $M(3,3,3)=7$.

The separate extension theorem multiplies $M$ by $a$ given a norm-preserving multiplication of type $[a,q,q]$ on an existing mode $q$. I tested the resulting bounds and overlapping formulas for consistency on all 6,399 sorted formats of orders 3 through 8 with sides 2 through 8.

A menu fixes at most $j$ product lines. Each unit target can choose one line and optimize its scalar. For $N=\prod_i n_i$, I checked $W_j=1$ for $1\le j<N$, $W_N=\sqrt{1-1/N}$ and $W_j>W_\infty=\sqrt{1-\tau^2}$ at every finite positive budget in TR-19. Compact attainment makes the strict rotation argument valid for the infimum. The excess squared error is bounded by $2^d\sum_i(n_i-1)/m^2$ once $j\ge\prod_i((2m+1)^{n_i}-(2m-1)^{n_i})$ for an integer $m\ge1$. `Menu/Infinite.lean` invokes `StructureCompetition.tendsto_W_atTop`. Separately, `Exact.restore` uses `RealProjection.Control.lift` for sign transfer.

I reviewed selected proof chains and ran independent arithmetic checks offline. I did not build Lean, replay proof terms, check novelty or independently validate the entire arithmetic algorithm.
