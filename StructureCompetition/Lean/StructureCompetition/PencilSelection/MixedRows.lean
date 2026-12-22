module

public import StructureCompetition.PencilSelection.QuarticSeries

/-!
# The five exact mixed quotient constraints

PAIR-OBSTRUCTION.md (3). Retain the shift coefficient γ without
dividing by it. These rows are exact identities on actual pairs,
so no convergence of the intermediate parameters is needed.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {Q L F G H S : ℝ[X]} {γ b : ℝ}

theorem MixedShape.first_rows (h : MixedShape F G H S Q L γ b) (hs : StandardPair F G) :
    mixedRow F G L 0 = 0 ∧ mixedRow F G L 1 = 0 ∧ mixedRow F G L 2 = 0 ∧
    mixedRow F G L 3 = 0 ∧ mixedRow F G L 4 = γ ∧ mixedRow F G L 5 = 0 := by
  have ht : L.coeff 4 = 1 := h.upper.2
  have hc : L.coeff 3 = 0 := h.upper.next
  have h₀ := h.entry hs 0 (by decide)
  have h₁ := h.entry hs 1 (by decide)
  norm_num at h₀ h₁
  have h₂ := h.entry hs 2 (by decide)
  have h₃ := h.entry hs 3 (by decide)
  norm_num [h₀,h₁] at h₂ h₃
  have h₄ := h.entry hs 4 (by decide)
  have h₅ := h.entry hs 5 (by decide)
  norm_num [h₀,h₁,h₂,h₃,reversed_index,ht,hc] at h₄ h₅
  exact ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩

structure MixedRows (r : ℕ → ℝ) (a b s γ : ℝ) : Prop where
  row5 : r 5 = 0
  row6 : r 6 = γ*(r 2-a)
  row7 : r 7 = γ*(r 3-b)
  row9 : r 9 + a*r 7 + b*r 6 = 0
  row10 : r 10 + a*r 8 + b*r 7 + s*r 6 = 0
  row11 : r 11 + a*r 9 + b*r 8 + s*r 7 = 0

theorem MixedShape.rows (h : MixedShape F G H S Q L γ b) (hs : StandardPair F G) :
    MixedRows (ratioAt F G) (Q.coeff 2) (Q.coeff 1) (Q.coeff 0) γ := by
  obtain ⟨_,_,h₂,h₃,h₄,h₅⟩ := h.first_rows hs
  have h₆ := h.entry hs 6 (by decide)
  have h₇ := h.entry hs 7 (by decide)
  have h₉ := h.entry hs 9 (by decide)
  have h₁₀ := h.entry hs 10 (by decide)
  have h₁₁ := h.entry hs 11 (by decide)
  have hl (k : ℕ) (hk : 4 < k) : L.coeff k = 0 :=
    coeff_eq_zero_of_natDegree_lt (h.upper.degree.trans_lt hk)
  norm_num [h₂,h₃,h₄,h₅,reversed_index,hl 5 (by decide),hl 6 (by decide),hl 7 (by decide)]
    at h₆ h₇ h₉ h₁₀ h₁₁
  rw [mixedRow_eq,revAt_le (by decide : 2 ≤ 4),sub_eq_zero] at h₂
  rw [mixedRow_eq,revAt_le (by decide : 3 ≤ 4),sub_eq_zero] at h₃
  simp only [mixedRow_high h.upper (by decide : 4 < 5),mixedRow_high h.upper (by decide : 4 < 6),
    mixedRow_high h.upper (by decide : 4 < 7),mixedRow_high h.upper (by decide : 4 < 8),
    mixedRow_high h.upper (by decide : 4 < 9),mixedRow_high h.upper (by decide : 4 < 10),
    mixedRow_high h.upper (by decide : 4 < 11)] at h₅ h₆ h₇ h₉ h₁₀ h₁₁
  refine ⟨h₅,?_,?_,h₉,h₁₀,h₁₁⟩
  · rw [h₂]
    change ratioAt F G 6 = γ*(L.coeff 2-Q.coeff 2)
    linarith only [h₆]
  rw [h₃]
  change ratioAt F G 7 = γ*(L.coeff 1-Q.coeff 1)
  linarith only [h₇]

end
end StructureCompetition.PencilSelection
