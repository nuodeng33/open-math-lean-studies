import StructureCompetition.PrefixFamilies.Moved

/-! Invertible affine substitution preserves the two missing degrees. -/
namespace StructureCompetition.PrefixFamilies
open Polynomial
open scoped Polynomial
noncomputable section
variable {Θ : Set Parameters} {S : Set ℝ} {r : ℕ}

theorem moved_forbidden (h : (movedImage Θ S 2 r).Nonempty) : r ≠ 21 ∧ r ≠ 23 := by
  obtain ⟨_,p,d,_,⟨a,_,ha,q,hq⟩,_⟩ := h
  have hd : (C a*X+C q).natDegree = 1 := by
    rw [natDegree_add_C,natDegree_C_mul ha,natDegree_X]
  have ht := forbidden hq
  rwa [natDegree_comp,d,hd,mul_one] at ht

theorem moved_forbidden_empty (Θ : Set Parameters) (S : Set ℝ) :
    movedImage Θ S 2 21 = ∅ ∧ movedImage Θ S 2 23 = ∅ := by
  exact ⟨Set.not_nonempty_iff_eq_empty.mp (fun h => (moved_forbidden h).1 rfl),
    Set.not_nonempty_iff_eq_empty.mp (fun h => (moved_forbidden h).2 rfl)⟩

#print axioms moved_forbidden
#print axioms moved_forbidden_empty
end
end StructureCompetition.PrefixFamilies
