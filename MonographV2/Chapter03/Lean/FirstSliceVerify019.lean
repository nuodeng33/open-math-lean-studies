import FirstSliceCertificate019
import FirstSliceUnit019

/-! A criterion for system 019 expressed by polynomial equalities and
divisibility. The linear system and target are over K[d]. For a given
nonzero pair (x,f), one pair of polynomial vectors suffices for all d. -/
namespace MultiplicationBudget.BReflection.TransferWide.System019.Cut.Slice
noncomputable section
open scoped Polynomial
set_option maxHeartbeats 2600000
variable {K : Type} [Field K]

def polynomialTest (x f : K) :=
  Smith.certificate (OverD.system x f) (OverD.rhs x f)

theorem verify_at (x f d : K) (h : polynomialTest x f) :
    ∃ v : Col → K, (primary d x f).matrix.mulVec v=(primary d x f).target := by
  have g := Smith.check (OverD.system x f) (OverD.rhs x f) h d
  rw [OverD.at_system,OverD.at_rhs] at g
  exact g

theorem polynomial_criterion [IsAlgClosed K] (x f : K) :
    polynomialTest x f ↔ ∀ d, (primary d x f).excluded := by
  rw [OverD.all_d_iff]
  exact Smith.certificate_iff _ _

theorem unit_polynomial (F : Type) [Field F] [CharP F 31] [IsAlgClosed F]
    [Algebra (ZMod 31) F] :
    (1 : Poly) ∈ ideal ↔
      (¬∃ z : ℕ → F, equations z ∧ z 1=0) ∧
      (¬∃ z : ℕ → F, equations z ∧ D z=0) ∧
      (¬∃ z : ℕ → F, equations z ∧ z 2=0) ∧
      (∀ x f : F, x≠0 → f≠0 → polynomialTest x f) := by
  rw [unit_pairs F]
  simp only [polynomial_criterion,OverD.all_d_iff]

#print axioms verify_at
#print axioms polynomial_criterion
#print axioms unit_polynomial
end
end MultiplicationBudget.BReflection.TransferWide.System019.Cut.Slice
