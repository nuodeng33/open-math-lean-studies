module

public import StructureCompetition.MatrixPolynomial.BlockComposition
public import StructureCompetition.MatrixPolynomial.BlockSigns
public import StructureCompetition.MatrixPolynomial.LeadingSignNorm
public import StructureCompetition.MatrixPolynomial.LeadingSignWords
public import StructureCompetition.MatrixPolynomial.SharpRangesFamily
public import StructureCompetition.MatrixPolynomial.CubeHomeomorph
public import StructureCompetition.MatrixPolynomial.GlobalPresentation
public import StructureCompetition.MatrixPolynomial.CriticalGlobal
public import StructureCompetition.MatrixPolynomial.MaximalGap
public import StructureCompetition.MatrixPolynomial.CoefficientStability

/-!
# Matrix Polynomials Umbrella Module (P3: `StructureCompetition/MATRIX-POLYNOMIAL.md`)

Re-exports the implemented results of matrix-polynomial structure competition on
`HermitianMat 𝕜 n` (`𝕜 = ℝ` or `𝕜 = ℂ`):
- `MultisetCounting`: minimal interval covers, greedy separation witnesses, monotone words,
  sphere monotone words, and block products.
- MaximalGap: maximal output ranges, classification and an explicit gap example.
- CoefficientStability: the sharp open family and the uniform positive error bound.
- `ScalarBranches`: odd-degree positive-leading polynomials, critical points, monotone branches,
  cover number `τ`, cubic family, and odd-degree upper bound.
- `SharpDegreeBound`: exact attainability of `Nat.choose (n + (D - 1) / 2) n` for every odd `D`.
- `SpectralLocus`: Hermitian matrices, sorted eigenvalues, Weyl's inequality, `matPoly P`.
- `MatrixOpenLocus`: §1 Lemma 1 exact characterization `openLocus (matPoly P) = robustLocus (matPoly P)`.
- `MatrixComponents`: §1 Lemma 2 Givens-rotation unitary orbit connectedness, component-word
  bijection, and closed-output formula Eq. (2).
- `OperatorNorm`: §4 cubic Schatten `t`-norm private targets, §5 operator-norm ball/sphere
  error curves Eqs. (4)–(5).
- DifferentialCriterion: the real Fréchet derivative and its exact spectral criterion.
- BlockAnalytic and BlockSigns: analyticity, derivatives, mixed leading signs and block counts.
- LeadingSign: signed scalar ranges, output isometries and original component labels.
- SharpRanges: the sharp descending intervals and uniform private witnesses.
- BlockComposition: the product map, its actual components, and the exact ball and sphere counts.
- `Main`: §2 Flagship Main Theorem Eq. (1) (operator norm & arbitrary real norms), global exact
  strategy count, presentation minimality, and sharp odd-degree bound.
-/
