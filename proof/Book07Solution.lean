module
public import CubicActualComplete
public import CubicJumpLiteral
public import SignCompetition.Artificial
public import SignCompetition.ArtificialCurvesFinal
public import StructureCompetition.Intrinsic.OpenPresentation
public import StructureCompetition.Intrinsic.ProperMinimum
public import StructureCompetition.NormRobustness
public import StructureCompetition.SemiGeometry.Maximal
public import StructureCompetition.SemiGeometry.Stabilization
public import StructureCompetition.Triangulation.FixedTarget
public import StructureCompetition.Triangulation.ProperRealization
public import StructureCompetition.Triangulation.SharpCount

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace BookSeven
open Set Polynomial SignBudget StructureCompetition
/-- The two weights of an affine program, intercept first. -/
abbrev Weights := Fin 2 → ℝ
/-- The zero-product readout, expanded from the two slots of the original compiler.
The full interval starts at zero, and both coordinate signs are evaluated. -/
def affine (z : Weights) : Poly :=
  ∑ i ∈ Finset.range 2, C (if h : 2*0+i < 2 then z ⟨_,h⟩ else 0) *
    (if i = 0 then 1 else X)
/-- Continuous pairs of function values over the positive band with the uniform norm. -/
abbrev Trace (a : ℝ) := C(Icc a 1, ℝ × ℝ)
/-- Pair of polynomial values at a point and its negative. -/
def view (a : ℝ) (p : Poly) : Trace a :=
  ⟨fun x => (p.eval x.val, p.eval (-x.val)),
    (p.continuous.comp continuous_subtypeVal).prodMk
      (p.continuous.comp continuous_subtypeVal.neg)⟩
/-- The constant target pair of opposite signs. -/
def goal (a : ℝ) : Trace a := ContinuousMap.const _ (1, -1)
/-- Trace of the affine polynomial on both bands. -/
def output (a : ℝ) (z : Weights) := view a (affine z)
/-- Finite-dimensional span of the target, constant trace and linear trace. -/
def ambient : Submodule ℝ (Trace 0) :=
  Submodule.span ℝ (insert (goal 0) ((fun i : ℕ => view 0 (X^i)) '' Iic 1))
/-- The monomials one and X in the trace span. -/
def atom (i : Fin 2) : ambient :=
  ⟨view 0 (X^i.val), Submodule.subset_span (Or.inr ⟨i.val, Nat.le_of_lt_succ i.isLt, rfl⟩)⟩
/-- The full trace in the span, prior to the selection of a gap. -/
def finiteOutput (z : Weights) : ambient :=
  ∑ i : Fin 2, (affine z).coeff i.val • atom i
variable {Q : Type*} [TopologicalSpace Q]
/-- A robust component of the full trace map. -/
abbrev Branch (q : Q → Weights) := ConnectedComponents (robustLocus (finiteOutput ∘ q))
/-- All weight vectors supplied by the selected component. -/
def branchWeights (q : Q → Weights) (c : Branch q) : Set Weights :=
  q '' componentSet (finiteOutput ∘ q) c
/-- Infimum of the uniform error on one gap using the indicated weights. -/
def value (A : Set Weights) (δ : ℝ) := Metric.infDist (goal δ) (output δ '' A)
/-- Error budgets achieved at all specified gaps with one fixed weight vector. -/
def fixedBounds (D : Set ℝ) (A : Set Weights) : Set ℝ :=
  {r | ∃ z ∈ A, ∀ δ ∈ D, Fits (affine z) δ r}
/-- The intercept and slope slots. -/
def pair (b a : ℝ) : Weights := ![b,a]
/-- Change of parameters inserting a flat interval at slope four thirds. -/
def artificial (p : ℝ × ℝ) : Weights := pair p.1 (4/3 + deadzoneMap p.2)
/-- Optimal error for the left component as a function of gap. -/
def leftCurve (δ:ℝ) : ℝ := if δ≤1/2 then 1-4*δ/3 else (1-δ)/(1+δ)
/-- Optimal error for the right component as a function of gap. -/
def rightCurve (δ:ℝ) : ℝ := if δ<1/2 then (1-δ)/(1+δ) else 1/3
/-- The two tested gaps, one quarter and three quarters. -/
def twoGaps : Set ℝ := {1/4,3/4}
/-- The unaltered parameter space has one full-weight branch with the optimal error infimum for every gap. -/
theorem raw_single_branch :
    ∃ c : Branch (id : Weights → Weights), branchWeights id c = univ ∧
      ∀ δ : ℝ, value (branchWeights id c) δ = E 0 δ := SignCompetition.Zero.raw_single_branch
/-- The new presentation has exactly two branches with the stated four distinct gapwise costs. -/
theorem artificial_exact :
    ∃ l r : Branch artificial, l ≠ r ∧ (∀ c : Branch artificial, c = l ∨ c = r) ∧
      value (branchWeights artificial l) (1/4) = 2/3 ∧
      value (branchWeights artificial l) (3/4) = 1/7 ∧
      value (branchWeights artificial r) (1/4) = 3/5 ∧
      value (branchWeights artificial r) (3/4) = 1/3 := SignCompetition.Zero.artificial_exact
/-- No one branch is optimal at both gaps. -/
theorem artificial_no_common_optimum :
    ¬ ∃ c : Branch artificial, value (branchWeights artificial c) (1/4) = E 0 (1/4) ∧
      value (branchWeights artificial c) (3/4) = E 0 (3/4) := SignCompetition.Zero.artificial_no_common_optimum
/-- The full curves cross at a common unattained infimum. The right branch has the same two-gap minimax value as the unrestricted model. -/
theorem artificial_section74 :
    ∃ l r:Branch artificial,l≠r ∧ (∀ c:Branch artificial,c=l∨c=r) ∧
      (∀ δ∈Ioo (0:ℝ) 1,value (branchWeights artificial l) δ=leftCurve δ ∧
        value (branchWeights artificial r) δ=rightCurve δ) ∧
      (∀ δ∈Ioo (0:ℝ) (1/2),value (branchWeights artificial r) δ<value (branchWeights artificial l) δ) ∧
      (∀ δ∈Ioo (1/2:ℝ) 1,value (branchWeights artificial l) δ<value (branchWeights artificial r) δ) ∧
      (∀ c:Branch artificial,value (branchWeights artificial c) (1/2)=1/3 ∧
        ¬∃ z∈branchWeights artificial c,Fits (affine z) (1/2) (1/3)) ∧
      sInf (fixedBounds twoGaps (branchWeights artificial l))=2/3 ∧
      sInf (fixedBounds twoGaps (branchWeights artificial r))=3/5 ∧
      sInf (fixedBounds twoGaps (univ:Set (Weights)))=3/5 := SignCompetition.Zero.artificial_section74
end BookSeven

end
#print axioms StructureCompetition.SemiGeometry.attainability
#print axioms StructureCompetition.SemiGeometry.stabilization
#print axioms StructureCompetition.Intrinsic.proper_simultaneous_minimum
#print axioms StructureCompetition.Intrinsic.Presentations.open_presentation
#print axioms StructureCompetition.Triangulation.proper_minimum_and_homotopies
#print axioms StructureCompetition.Triangulation.proper_fixed_target
#print axioms StructureCompetition.Triangulation.proper_largest
#print axioms StructureCompetition.theorem3_norm_robust_strict_advantage
#print axioms StructureCompetition.cubic_actual_stable_two
#print axioms StructureCompetition.cubic_zero_stable_error
#print axioms StructureCompetition.cubic_stable_jump_limit
#print axioms BookSeven.raw_single_branch
#print axioms BookSeven.artificial_exact
#print axioms BookSeven.artificial_no_common_optimum
#print axioms BookSeven.artificial_section74
#print axioms StructureCompetition.Triangulation.sharp_count
