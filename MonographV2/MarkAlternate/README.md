# The split arms at 2,065,961

The reference is Section 10.6.1, in the paragraph beginning “The second calculation”. The book specifies the prime, all 43 variations, the differential of the moving denominator, regularity for 21 pairs, and the responses of the first two prefix coordinates on three ordinary directions. The individual residues appear in the accompanying research log.

The source at revision `9cb4492429ef0e7cd4545874d4c7b2ac36c991f2` is [seven_mark_direct.py](https://github.com/nuodeng33/open-math-lean-studies/blob/9cb4492429ef0e7cd4545874d4c7b2ac36c991f2/MultiplicationBudget/general-degree/seven_mark_direct.py). Its [printed output](https://github.com/nuodeng33/open-math-lean-studies/blob/9cb4492429ef0e7cd4545874d4c7b2ac36c991f2/MultiplicationBudget/general-degree/seven-mark-max-replay.txt) gives the second example only. The letter B reproduces that script, including the residue order. A applies its same direct product and quotient rules to the unperturbed example at the seven rational roots in their written order.

## Source and checks

* In [MarkAltData](Lean/MarkAltData.lean), `model` evaluates the six quotient coordinates and interpolates the two corrections at 0 and 1. The kernel checks the modular unit equations, the two centers, the distinct roots, the 14 parameters and six readout coefficients in each arm, and all nonzero separations.
* In [MarkAltModel](Lean/MarkAltModel.lean), each coefficient list starts at degree zero. `differential` includes the derivative of the common basis. `column` differentiates G, F, their product and its readout. Prefix directions occupy columns 0 to 7, arms 8 to 21 and 22 to 35, beta 36, and the final readout 37 to 42. Rows are Y₀ to Y₄₂. All indices start at zero.
* Each pair checks all 43 columns against that definition before computing its determinant. The triangular factors certify `LU = T J` with `det T = det L = 1`. The three inverse columns satisfy `J B = (e₃,e₅,e₆)`. Their first two rows are the responses of d and e. The low 21 bits of each packed integer contain its first coefficient.
* [MarkAltAll](Lean/MarkAltAll.lean) combines the equations in lexicographic order on unordered pairs, first index smaller than the second. Its declarations are in `MF25.MarkAlt`. These are finite-field certificates. The real branch and neighborhood results are separate proofs, as are the 1,000,003 coordinate-pivot test and the geometric chamber count.
* The [polynomial interpretation](Lean/MarkAltPolynomial.lean) proves the list operations equal the operations of K[X]. It also proves pair reconstruction from the arms with the chosen reciprocal, and identifies every matrix entry as an ordinary coefficient of the displayed product rule.

## Reproduction

Run `python -B alternate.py` to check the [two roots and their imports](Plan.json). The [build](../../.github/workflows/mark-alternate.yml) uses Lean 4.37.1 with kernel trust level zero.

To regenerate the 44 derived Lean files in memory, use Python 3.12 with python-flint 0.9.0 and run `python -B produce.py`. The [driver](produce.py) checks the original [calculation](seven_mark_direct.py) against its SHA-256 digest and compares the two tables with the checked-in Lean sources. The optional Python calculation is independent of the Lean build.
