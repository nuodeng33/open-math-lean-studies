import KSFinalReIntrinsic

namespace KSFinal
noncomputable section
namespace RamifiedEight
open SpectralMenu StructureCompetition SupportChoice RamifiedJet
open scoped Classical

variable {K : Type} [Field K] {E H c j e i : ℕ}

def Good (K : Type) [Field K] (j c : ℕ) : Prop :=
  0 < j ∧ Covers (ok K 8 64 c) j

theorem good_iff (K : Type) [Field K] (hj : 0 < j) :
    Good K j c ↔ peak j * 64 ≤ c :=
  ⟨fun h => (covers_peak K (by decide : 0 < 64) hj).1 h.2,
    fun h => ⟨hj,(covers_peak K (by decide : 0 < 64) hj).2 h⟩⟩

theorem middle_pareto (K : Type) [Field K] :
    Good K 3 1536 ∧
     ∀ j c, Good K j c → j ≤ 3 → c ≤ 1536 → j = 3 ∧ c = 1536 := by
  refine ⟨(good_iff K (by decide : 0 < 3)).mpr le_rfl,?_⟩
  intro j c h hj hc
  have hp := h.1
  have hl := (good_iff K hp).mp h
  have hh : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hh with rfl | rfl | rfl <;> norm_num [peak] at hl ⊢ <;> omega

def price (a b : ℝ) (j c : ℕ) := a * j + b * c

theorem never_weighted (K : Type) [Field K] (a b : ℝ) (hne : 0 < a+b) :
    ∃ j c, Good K j c ∧ price a b j c < price a b 3 1536 := by
  by_cases h : price a b 2 2240 < price a b 3 1536
  · exact ⟨2,2240,(good_iff K (by decide : 0 < 2)).2 le_rfl,h⟩
  refine ⟨4,512,(good_iff K (by decide : 0 < 4)).2 le_rfl,?_⟩
  unfold price at *
  norm_num at h ⊢
  linarith only [h,hne]

theorem unsupported (K : Type) [Field K] :
    Good K 3 1536 ∧
    (∀ j c, Good K j c → j ≤ 3 → c ≤ 1536 → j = 3 ∧ c = 1536) ∧
    (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a+b →
      ∃ j c, Good K j c ∧ price a b j c < price a b 3 1536) :=
  ⟨(middle_pareto K).1,(middle_pareto K).2,fun a b _ _ => never_weighted K a b⟩

end RamifiedEight
end
end KSFinal
