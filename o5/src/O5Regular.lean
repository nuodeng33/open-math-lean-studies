module

public import Mathlib.RepresentationTheory.Character
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

open Finset
open scoped BigOperators
namespace MAIS.O5Regular
noncomputable section
variable {G : Type} [Group G] [Fintype G]

def regular (G : Type) [Group G] [Fintype G] : FDRep ℂ G :=
  FDRep.of (Representation.leftRegular ℂ G)

theorem regular_char [DecidableEq G] (g : G) :
    (regular G).character g = if g = 1 then (Fintype.card G : ℂ) else 0 := by
  classical
  change LinearMap.trace ℂ (MonoidAlgebra ℂ G) (Representation.leftRegular ℂ G g) = _
  rw [LinearMap.trace_eq_matrix_trace ℂ (MonoidAlgebra.basis G ℂ)]
  have h (i : G) :
      LinearMap.toMatrix (MonoidAlgebra.basis G ℂ)
        (MonoidAlgebra.basis G ℂ) (Representation.leftRegular ℂ G g) i i =
      if g = 1 then 1 else 0 := by
    rw [LinearMap.toMatrix_apply]
    rw [MonoidAlgebra.basis_apply, Representation.ofMulAction_single]
    change (Finsupp.single (g*i) (1:ℂ)) i = _
    rw [Finsupp.single_apply]
    by_cases hg : g = 1
    · simp [hg]
    · have h : g*i ≠ i := fun h => hg (mul_right_cancel (h.trans (one_mul i).symm))
      simp [hg,h]
  unfold Matrix.trace
  simp only [Matrix.diag_apply,h]
  split_ifs <;> simp

end
end MAIS.O5Regular
#print axioms MAIS.O5Regular.regular_char
