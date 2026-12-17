module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Instances.Matrix

@[expose] public section
open Matrix Polynomial Filter Topology
open scoped BigOperators NNReal
namespace IE28
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Collocation matrix obtained by integrating the Lagrange cardinal basis. -/
def collocationQ (c : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j => ∫ t in (0:ℝ)..c i, (Lagrange.basis Finset.univ c j).eval t

/-- Entrywise inclusion of real matrices into complex matrices. -/
def cm : Matrix ι ι ℝ →+* Matrix ι ι ℂ := Complex.ofRealHom.mapMatrix

theorem complexRootDomain : IsDomain ℂ := instIsDomain

/-- Maximum modulus of the complex characteristic roots, with the empty maximum zero. -/
def rootRadius (M : Matrix ι ι ℂ) : ℝ :=
  ((@Polynomial.roots ℂ _ complexRootDomain M.charpoly).toFinset.sup (fun z => ‖z‖₊) : ℝ≥0)

/-- Strictly increasing positive nodes with final node normalized to one. -/
abbrev NormalizedChamber (n : ℕ) :=
  { c : Fin (n+1) → ℝ // StrictMono c ∧ (∀ i, 0 < c i) ∧ c (Fin.last n) = 1 }

/-- A relatively open family with a dyadic member where no positive diagonal makes the error matrix nilpotent. -/
theorem theorem_one {n : ℕ} (h : 12 ≤ n+1) :
    ∃ O : Set (NormalizedChamber n), IsOpen O ∧ O.Nonempty ∧
      (∃ c ∈ O, ∃ m : ℕ, ∀ i, ∃ a : ℤ, c.val i = (a : ℝ) / (2:ℝ)^m) ∧
      ∃ ε > 0, ∀ c ∈ O, ∀ d : Fin (n+1) → ℝ, (∀ i, 0 < d i) →
        ε ≤ rootRadius ((1 : Matrix _ _ ℂ) - cm ((diagonal d)⁻¹ * collocationQ c.val)) := by
  sorry

end
end IE28
