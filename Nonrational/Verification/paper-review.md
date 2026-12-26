# Mathematical audit of *Thirteen vertices suffice for a nonrational four-polytope*

**AI-assisted review by an OpenAI model. This is not human peer review.**

Reviewed on 26 December 2026 UTC. The source was `Nonrational/Paper/thirteen.tex`, SHA-256 `6cf6543d6c9a9958d61204337a8bff9ae7416db28bd740ab8d1098cae368af9c`, before the repository revision was inserted into the link.

## Assessment

The manuscript supplies a valid argument for the two realization-field claims, the ordinary minimum ranks, the one-entry approximation and the two-labelling result. I found no remaining mathematical gap in these claims. I read the argument independently and recomputed the finite checks directly from the TeX tables with integer arithmetic. I used neither prior reviews nor the project's verification programs or Lean results as evidence.

The example with thirteen vertices establishes the upper bound. The lower bound of eleven uses the cited rationality result through ten vertices. I did not independently audit that external theorem, the literature history, release links, or the reports of formal verification. The paper does not determine the exact minimum.

## Incidence and geometry

I parsed both zero-set columns and the exact, integer and polynomial point and form data for each size. In the exact models I multiplied in $\mathbb Z[\tau]$ using $\tau^2=1-\tau$. I checked each required zero as a pair of zero coefficients and each positive value by both printed endpoint tests and the sign of $(2a-b)+b\sqrt5$ for $a+b\tau$. All first coordinates are positive. The counts below refer to checks at each specified position.

| Check | 13 labels | 14 labels |
| --- | ---: | ---: |
| Prescribed zeros | 104 | 105 |
| Prescribed positives | 169 | 175 |
| Ordered pairs separated even after omitting the exceptional row | 156 | 182 |
| Valid implication certificates | 7 | 7 |
| Independent quadruples among those tested | 707 of 715 | 987 of 1001 |
| Face numbers in dimensions 0 through 3 | (13, 46, 54, 21) | (14, 48, 54, 20) |

Both triangular tests on $D,E,Z,U,V$ hold, including the two single-coordinate restrictions in the first rows. After normalization this gives full affine dimension. For each label, summing the supporting functions for its incident rows exposes the singleton. Every vertex of a finite hull belongs to its generating set. A face-poset isomorphism preserves the vertices and their membership in the selected faces, which remain exposed. The revised ambient-space convention is sound. A nonzero minor selects four coordinates that give an affine isomorphism on the affine hull and preserve $K$-valued inputs.

As a separate check I formed signed minors of all quadruples, used exact signs to retain supporting hyperplanes, and collected their distinct zero sets. These agree exactly with the listed rows. Closing under intersections and grading by chain length gives the face numbers above. Completeness of this enumeration is unnecessary for the obstruction.

## The forced field

For each implication I checked the three triangular nonvanishing tests and the two distinct common vanishing rows. The three independent premise vectors span the common kernel since the latter has dimension three. This works for arbitrary models in five coordinates. In particular the replacement of $d$ by $V$ at size thirteen is supported by the new rows 8 and 11.

All scaling denominators and ratio factors are strictly positive. The first implication gives two identities. In all, the seven implications yield $a(X)=c(X)$, $v(X)=b(X)$, $b(A)=xc(A)$, $a(C)=b(C)$, $a(A)=b(A)+c(A)$, $(1+x)b(F)=xa(F)$, $(1+x)(b(C)-v(C))=xa(C)$ and $v(C)=xa(C)$. Thus $(1-x^2)a(C)=xa(C)$ with $a(C)>0$ and $x>0$. The unique positive root is $\tau$.

Inverting the basis matrix over $K$ puts all expansion coefficients in $K$. The restrictions of $\alpha,\beta$ cancel their real scale factors in $x=c_{YD}c_{XE}/(c_{YE}c_{XD})$. Consequently $2x+1=\sqrt5\in K$ even with arbitrary real supporting forms. The explicit normalized points prove sufficiency for one fixed type at each size.

## Ordinary rank and the rational limit

The triangular minor forces rank at least five. At rank five a real factorization gives a model and the ratio uses only four matrix entries, so it lies in the entry field. The exact witnesses attain five over fields containing $\sqrt5$. The integer products differ from the required signs only at $(3,W)$ and $(16,W)$ with respective values 1 and 2. Direct integer elimination gives rank five before each correction and six afterwards. Replacing one entry changes rank by at most one.

I substituted $t=(4+5u)/(8+8u)$, cleared denominators to degrees two and four, and divided by the positive integer content separately for every point and form. Convolution gives respectively 103 and 104 identically zero products and 169 and 175 products with all seven coefficients positive. The minimum among the latter coefficients is one in each case. The exceptional coefficient lists, in ascending order, are

- $[16,80,159,156,74,12,-1]$ for thirteen labels
- $[512,2304,3968,3184,1110,92,-10]$ for fourteen labels.

They expand the two printed factorizations exactly. The common factor $16+16u-u^2$ is positive on $[0,8+4\sqrt5)$ and vanishes at the upper endpoint, where $t=\tau$. Rational approach from below gives convergent polynomial factors and preserves every other required positive entry at or above one. The rank witness omits $W$.

## Binary-support menus

Nonempty subsets of the finite binary cube are closed and two distinct vectors have sup distance one. Therefore the infimum at a positive budget is either zero for a covering menu or one if none exists. A single covering list gives exactly the model required for field descent.

For the integer points, the minimum chart denominator $100(x+y+z)+r+s$ is one in each table. The change of coordinates is invertible and normalization preserves signs. Both alternate triangular tests pass after the exceptional row is dropped, and the ordered-pair checks above ensure that every normalized point remains a vertex. The permutation $(Z\ C)(B\ E)$ converts the zero set $CEFUW$ from row 5 or 19 into $ZBFUW$. Two distinct labellings of the same rational vertex set therefore cover all targets. This proves the stated values of $W_j$, $W_\infty$ and $\Gamma$ with fixed target positions and the binary output metric.

**Revision note.** The release version clarifies the scalar retraction and supplies a permanent source link. The finite data and the statements are unchanged.
