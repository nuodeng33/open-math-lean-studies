module
public import BQuarterActualLink.OriginalDegree
public import PencilJac.Physical
public import PencilJac.Check0
public import PencilJac.Check1
public import PencilJac.Check2

/-! Dominance of both successive specializations of the ordered map. -/
@[expose] public section
namespace MF25.BGenericSquare
open MultiplicationBudget StagesB PencilJac
noncomputable section

def actualG0Family : Fin 31 → P 31 := G₀ MvPolynomial.X
def mixedFamily : Fin 31 → P 31 := H MvPolynomial.X

theorem symbolic_F (i : Fin 31) :
    originalFpoly i = value inputVars (initialF i.val) := valueF _ i
theorem symbolic_G (i : Fin 31) :
    actualG0Family i = value inputVars (initialG i.val) := valueG _ i
theorem symbolic_H (i : Fin 31) :
    mixedFamily i = value inputVars (initialH i.val) := valueH _ i

theorem actualF_independent_from_jacobian : AlgebraicIndependent ℚ originalFpoly := by
  rw [funext symbolic_F]
  exact F_independent

theorem actualG0_independent : AlgebraicIndependent ℚ actualG0Family := by
  rw [funext symbolic_G]
  exact G_independent

theorem mixed_independent : AlgebraicIndependent ℚ mixedFamily := by
  rw [funext symbolic_H]
  exact H_independent

def sampleValue (f : Forms 31) :=
  (MvPolynomial.aeval sample : P 31 →ₐ[ℚ] ℚ).toRingHom.mapMatrix (jacobian f)

/-- Column order within each output character, at source inputs 1 through 31.
A single integral matrix appears both in the rational evaluation and in
the modular determinant statement for each output family. -/
theorem original_jacobians :
    ∃ A B C : Matrix Ix Ix ℤ,
       sampleValue originalFpoly = (Int.castRingHom ℚ).mapMatrix A ∧
       sampleValue (actualG0Family ∘ colG) = (Int.castRingHom ℚ).mapMatrix B ∧
       sampleValue (mixedFamily ∘ colH) = (Int.castRingHom ℚ).mapMatrix C ∧
       ((Int.castRingHom K101).mapMatrix A).det = 22 ∧
       ((Int.castRingHom K101).mapMatrix B).det = 41 ∧
       ((Int.castRingHom K101).mapMatrix C).det = 71 := by
  rw [funext symbolic_F,funext symbolic_G,funext symbolic_H]
  exact ⟨sampleMatrix rows0,sampleMatrix rows1,sampleMatrix rows2,
    sample_matrix rows0,sample_matrix rows1,sample_matrix rows2,
    jacobianF,jacobianG,jacobianH⟩

#print axioms actualF_independent_from_jacobian
#print axioms actualG0_independent
#print axioms mixed_independent
#print axioms original_jacobians
end
end MF25.BGenericSquare
