# The full-dimensional six-product degree-32 charts

In this note a multiplication of polynomials of degrees \(a,b\) is denoted \(a\times b\). Polynomial images and Euclidean closure are over the real numbers. The ambient space of exact degree-32 coefficient vectors is the open set \(v_{32}\ne0\) in \(\mathbb R^{33}\).

**Classification.** Up to exchanging operands, reordering independent gates, and changing generators within their already available linear span, only the following three gate families can contribute an open subset of the degree-32 coefficient space:

| Common products | Fourth | Fifth | Sixth | Exact Jacobian minor modulo 101 |
|---|---|---|---|---:|
| \(1\times1,\ 2\times2,\ 4\times4\) | \(4\times8\) | \(4\times12\) | \(16\times16\) | 48 |
| same | \(4\times8\) | \(8\times12\) | \(12\times20\) | 30 |
| same | \(4\times8\) | \(12\times12\) | \(8\times24\) | 59 |

These minors certify a real open image for each family. They do not establish that the union is Euclidean dense. The following reductions include runs with a redundant gate, equal pivot degrees, or cancellation of leading terms.

## Exhaustion of circuits

Put a generator of each increasing pivot degree in monic form. Subtract scalar terms from the factors and divide out their leading coefficients. The discarded terms of a product then belong to the already available span. With distinct pivots \(0=d_0<d_1<\cdots\), any nonconstant factor with index \(i\) has the form \(B_i+\sum_{h=1}^{i-1} u_h B_h\). Adding earlier basis elements to the new generator again preserves the available span.

Each gate can at most double the largest available degree. If all six gates strictly increase it, enumerate all sums of two existing degrees greater than the previous maximum. Leading terms of the unique highest generator cannot cancel against earlier generators. When the final maximum is greater than 32 the first five gates had maximum at most 32, so a degree-32 output in this case must have zero coefficient on the final product. It is then already a five-gate output. Thus it suffices to classify terminating maximum 32, which gives twenty increasing paths counting operand choices.

If only five steps increase the maximum, all five are doublings with successive maxima \(2,4,8,16,32\). A redundant extra step makes a five-gate circuit. Otherwise, immediately before the one nongrowing step, the earlier generators have distinct powers of two as their nonconstant pivot degrees. Let the extra product have degree \(d\). Each of its two positive-degree operands uses only generators of degree strictly less than \(d\); a higher generator cannot cancel in a distinct-pivot basis. Move this product earlier across all gates of degree greater than \(d\) and retain their original expressions. If \(d\) is new, the result is one of the increasing paths. Otherwise two powers of two sum to the power of two \(d\) only by \(d/2+d/2\), giving a duplicate of one doubling at \(d=2,4,8,16,32\). Replace the second new generator \(Q\) by \(Q-P\), where \(P\) is the first monic generator of that degree. This need not specify the degree of the difference, which can drop or vanish. Both the dimension arguments below and the verifier allow that possibility.

## Upper bounds for the increasing paths

The factor formula gives at most \(i+j-2\) additional parameters. A sharper alternative compares a new monic product with \(B_i B_j\). The difference has degree at most
\[
M=\max\Bigl(\{d_i+d_h:1\le h<j\}\cup\{d_j+d_h:1\le h<i\}\Bigr).
\]
When both sets are empty the difference is zero. Eliminate earlier pivot coefficients in descending order. The variation modulo their span uses at most the number of integers in \([0,M]\) absent from the pivot list. The fixed base product also reduces by the old pivots. Its resulting coefficients are polynomial in the old chart parameters because the basis is monic. We can use the smaller of this count and \(i+j-2\) at each step. Finally eight unrestricted parameters suffice for the output vector in the final span.

Two additional bounds are needed.

1. For the prefix \(0,1,2,4,6\), let \(H=B_6,\ G=B_4\). The next \(6\times6\) product belongs to \(H^2+HL+L^2\) where \(L=\operatorname{span}\{x,x^2,G\}\). In the varying part, only \(HG\) can exceed degree eight. Modulo the old span, degree at most eight has at most four directions, at degrees \(3,5,7,8\). This gives at most five new parameters.
2. For the initial doublings through degree eight choose \(G=x^4+c x^3\) and \(H=G^2+u x^6+v x^5+w x^3\). Indeed the two normalized degree-four factors differ from \(G\) by combinations of \(x,x^2\); reduce their product minus \(G^2\) by the earlier pivots. Thus \(G,H\) cost four parameters in total and \(\deg(H-G^2)\le6\). Suppose the output has ordinary degree at most four in the five symbols \(1,x,x^2,G,H\). Group terms by powers of \(H\). Modulo univariate polynomials of degree at most 22, only the following terms remain:
\[
 \gamma H^4+H^3 L+\mu H^2G^2,\qquad L\in\operatorname{span}\{1,x,x^2,G\}.
\]
In the \(H^2\) component only \(G^2\) has degree above six among the products of at most two lower symbols. Also \(H^2(G^2-H)\) has degree at most 22, so \(\mu H^2G^2\) can be absorbed into \(H^3L\). The ten coefficients at degrees 23 through 32 therefore belong to a polynomial image with only nine parameters: \(c,u,v,w,\gamma\), and four coefficients of \(L\). Appending the 23 unrestricted lower coefficients yields an upper bound of 32. The computation tests the degree-four hypothesis by assigning initial symbolic degree one to the five generators, bounding each linear factor by the maximum over its accessible generators, and adding the two factors' bounds at each later gate.

The exact loops in **classify.py** apply these two arguments together with the elementary parameter count. Exactly the three displayed increasing families survive. The other seventeen are covered by polynomial charts of dimension at most 32.

## Duplicate doublings

- **Degree two.** The available linear span is unchanged by the duplicate. Five doublings use at most \(0+1+3+6+8\) new scalar coordinates and seven output coordinates, giving 25.
- **Degree four.** Either the duplicate adds nothing, or its reduced difference supplies the missing cubic. In the latter case the span through four is the whole space of degree at most four. The three remaining doublings cost at most \(3+8+10\) coordinates and the output eight, giving 29.
- **Degree eight.** The shared lower span is \(V=\operatorname{span}\{1,x,x^2,G\}\). Both degree-eight products lie in \(G^2+V+\operatorname{span}\{x^3,x^5,x^6\}\). Their difference, reduced modulo \(V\), is in the last three-dimensional span. If nonzero, normalize its highest nonzero coefficient to one, using at most two parameters on each of the three pivot choices. Reduce the first degree-eight product modulo this difference and \(V\); at most two further free coefficients remain. With one parameter for \(G\), the two subsequent doublings cost \(8+10\), and the output eight, giving at most 31. If the difference vanishes modulo \(V\), discard the redundant gate.
- **Degrees 16 and 32.** After the independent prefix through eight, the final output has ordinary degree at most four in its five available symbols, also when a difference cancels. The high-coefficient argument therefore applies and gives 32.

## Why the excluded families do not affect density

For any polynomial map from \(\mathbb R^m\) to \(\mathbb R^{33}\) with \(m<33\), its 33 coordinate polynomials are algebraically dependent over \(\mathbb R\). A nonzero polynomial in 33 variables consequently vanishes on the image and its Euclidean closure. For a finite union multiply those nonzero relations. Such a zero set has empty interior, since a polynomial vanishing on a nonempty open box vanishes identically. If all degree-32 outputs were dense but the three surviving images together were not, a nonempty relatively open set in \(v_{32}\ne0\) would have to be covered by that proper closed zero set. The open degree locus is open also in \(\mathbb R^{33}\), so this is impossible.

For the converse direction of the dimension classification, run **python classify.py** here with NumPy installed. Integer parameters are selected by Python's reproducible seed 1. The script differentiates the actual six-product chart by the product rule, then directly verifies a 33-column Jacobian minor mod 101. Parameters are ordered by gate, left then right factor, earlier nonconstant generator index, followed by eight output coefficients. Column indices in the printed minors start at zero. All arithmetic between modular reductions fits signed 64-bit integers: the longest convolution has 33 products of operands at most 100, and at most two such sums form a derivative term. A nonzero modular determinant implies a nonzero real Jacobian minor at the lifted integer assignment. The inverse function theorem then gives an open image. A deficient sampled rank is never used to infer an upper bound.

## Lean verification of the classification

From **MatrixFormal**, run **lake build MatrixCertificates.MultiplicationClassifyResult MatrixCertificates.MultiplicationRank32Open**. The theorem **MultiplicationBudget.Classify32.cover_with_hypersurface** provides a single nonzero polynomial in the 33 output coefficients. Every exact-degree output from any program using at most six products either belongs to one of the three full charts or is a zero of that polynomial.

**MultiplicationBudget.Classify32.six_dense_iff_three_charts** proves that the original degree-32 density condition is equivalent to density of the union of those three families on the nonzero-leading-coefficient locus. **dSix_eq_32_iff_three_charts** gives the same criterion for the actual maximum. Each factor or output weight ranges independently through all reals. The kernel proof treats nongrowing and cancelling paths directly using span inclusions, including the two-octic plane bound, and discards a last product of excessive degree only when the target can already be formed from the remaining span. The explicit reordering route above is an alternative explanation.

**MultiplicationBudget.Rank32.all_coefficient_images_open** gives an actual Euclidean neighborhood in the full 33 real monomial coefficients separately for each chart. The proof uses the product rule, explicit inverse certificates modulo 101 for derivatives at 33 evaluation points, the inverse function theorem over the reals, and injectivity of the evaluation Vandermonde matrix. The companion **Rank32.wire_computes** theorem checks the exact six-gate arithmetic for all 35 weights. The local rank test varies only the 33 active weights in its chosen minor. This distinction imposes no restriction on the full-chart density theorem. The headline classification and openness theorems use only the standard Lean axioms of propositional extensionality, classical choice and quotient soundness.
