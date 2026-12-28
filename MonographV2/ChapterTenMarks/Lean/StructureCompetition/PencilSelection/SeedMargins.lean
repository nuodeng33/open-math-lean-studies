module

public import StructureCompetition.PencilSelection.FactorMargins

/-!
# The strict numerical margins of the pair obstruction

PAIR-OBSTRUCTION.md §4. Undo χ = 2(2w+h-uv)/9 at the actual
weak factors. The reciprocal quotient and mixed rows refer to the
same monic pair.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

theorem seed_pair_margins (z : InBox) :
    let P := seedPrefix z.val
    let F := seedF z.val
    let G := seedG z.val
    9/10 < |2*P.h3+P.h-P.h6*P.h5| ∧ 3/25 < |ratioAt F G 6| ∧
      3/50 < |ratioAt F G 7| ∧ 1/2500 < |mixedMinor F G| := by
  have h := margins_checked z
  simp only [factorMargins,Bool.and_eq_true] at h
  have h₁ := margin_bound (by decide : 0<25) h.1.1.1
  have h₂ := margin_bound (by decide : 0<50) h.1.1.2
  have h₃ := margin_bound (by decide : 0<5) h.1.2
  have h₄ := margin_bound (by decide : 0<2500) h.2
  rw [commonLaurent_val] at h₁ h₂
  rw [commonMinor_val] at h₄
  have hr := seed_recipe z.property
  rw [checkedChi_val,weak_chi hr.standard hr.square.1 hr.square.2,abs_div,abs_mul] at h₃
  norm_num at h₁ h₂ h₃ h₄
  refine ⟨?_,h₁,h₂,h₄⟩
  linarith only [h₃]

end
end StructureCompetition.PencilSelection
