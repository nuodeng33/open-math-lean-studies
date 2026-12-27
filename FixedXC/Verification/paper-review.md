# Manuscript review for version 1

The proof snapshot is [71d9ca6c50c3](https://github.com/nuodeng33/open-math-lean-studies/tree/71d9ca6c50c3b569a5bc4cbd758f8e2845fc023c/FixedXC). The article was drafted after the fresh replay. This note records independent AI-assisted readings of three nonoverlapping parts of the manuscript against the source. The readers checked mathematics and scope. They did not run a second independent kernel implementation. No human peer review is claimed.

## Sections 1 through 10

An independent reader reconstructed the palette and Ramsey bounds, the single-substitution extraction with fixed anchors, the two directions in the scale inequality and the nonnegative residual. The branching count includes every slope, every colour and every ordered pair. The source identity is paid for in the auxiliary dictionary. The simultaneous width counts one primary dictionary per signature. The reader obtained the same constants for rank four as the text. The checked source digests for the two core import closures agree with [the detailed review](power-audit.md).

The review identified three places where the wording could obscure the quantifiers. The article explicitly requires a polytope, pads a positive facet budget with zero rows when necessary, and invokes a source decomposition only for a selected signature. It also distinguishes the two uses of a maximum. The receiving maximum controls the multiplier, while the source maximizer supplies the equality in the residual identity. Neither step requires two different rows with the same label to have equal values.

The question concerning vertices in [Kwan, Sauermann and Zhao, §13](https://arxiv.org/pdf/2006.08836#page=30) and the question concerning facets in [Shitov, Conjecture 6.3](https://www.mathnet.ru/php/getFT.phtml?jrnid=im&option_lang=eng&paperid=8698&what=fullteng#page=10) are stated separately. The general square-root question remains outside the result.

## Sections 11 through 13

A separate reader checked the endpoint criterion, zero rows, affine recovery in signed coordinates, cost under overlaps, grid obstruction, reflection argument, mask count, and both sides of the separated-row correction. The count on the grid concerns endpoint charts on the sample rows, including repetitions. It supplies no lower bound on arbitrary additive decompositions. See [the grid audit](grid-review.md).

The reader observed that the three-dimensional moment curve has positive ordered Vandermonde determinants without a spacing hypothesis. The revised discussion therefore leaves the logarithmic gap between the two estimates only in dimensions at least four. The lower example uses a choice of parameters and does not give a lower bound for any specified geometric progression.

## Sections 14 through 16

A third reader checked the support incidence space and the retraction on zero products, the radius of the strict adjacent-budget gap, the threshold, the finite witness and the two metric estimates. The packing argument counts separated dilations. The code absorbs the dilation into the coefficients, so the dimension in the exponent is the linear span dimension. The upper estimate rounds ratios down to keep the last coefficient bounded. See [the menu review](menu-geometry-review.md).

The chapter references were checked against the source of Xu and Wang, [*Structural Competition in Computation*](https://doi.org/10.5281/zenodo.25578336). The one-block example in §9.7 and the product example in §9.8 are distinguished in the article. The latter gives the exponential count. The target perturbation estimate is placed alongside §7.3.3, with the matrix proof in `menu_close`. The proof paths to `StructureCompetition.tendsto_W_atTop` and `StructureCompetition.W_le_menuErr` can be checked in the [recorded audit](verify.log). The power estimate for one dictionary has its own construction. The exponent for the decay of menu errors uses the new packing and rounding proofs.

## Limits of verification

The article gives ordinary real mathematical arguments. The kernel checks the declarations in the pinned Lean model. Bibliographic comparisons, attribution, the figure and descriptions of open directions are outside that check. The changes following the readings were to the article and documentation. No checked Lean module was modified.
