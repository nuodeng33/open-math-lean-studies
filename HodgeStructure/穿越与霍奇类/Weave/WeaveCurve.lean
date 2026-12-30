import GlyphPair

namespace FiniteHodge
open Finset
noncomputable section
variable {I : Type*} [Fintype I]
def curveSlots (d : I → ℤ) (i : I) := 3 * d i - 2

def CurveArises (d : I → ℤ) (s : Set I) (L : ℤ) :=
  ∃ t, uses s t ∧ dot d t = 0 ∧ cost (curveSlots d) t < L

theorem curveCompare {m : I → ℤ} (hm : ∀ i, 1 ≤ m i) (t : I → ℤ) :
    cost (curveSlots (gap m)) t ≤ cost (slots m) t ∧
      cost (slots m) t ≤ 3 * cost (curveSlots (gap m)) t := by
  unfold cost
  constructor
  · apply sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (by unfold curveSlots gap slots; linarith) (abs_nonneg _)
  · rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    unfold curveSlots gap slots
    linarith [hm i]

theorem surfaceToCurve {m : I → ℤ} {s : Set I} {L : ℤ}
    (hm : ∀ i, 1 ≤ m i) (h : Arises m s L) : CurveArises (gap m) s L := by
  obtain ⟨t,ht,he,hc⟩ := h
  exact ⟨t,ht,he,(curveCompare hm t).1.trans_lt hc⟩

theorem curveToSurface {m : I → ℤ} {s : Set I} {L : ℤ}
    (hm : ∀ i, 1 ≤ m i) (h : CurveArises (gap m) s L) : Arises m s (3*L) := by
  obtain ⟨t,ht,he,hc⟩ := h
  exact ⟨t,ht,he,(curveCompare hm t).2.trans_lt (by linarith)⟩

variable {J : Type*} [Fintype J]

theorem curveSupports {F : ℤ} (hf : 1 ≤ F) (v : I → J → ℚ) (hv : ∀ i, v i ≠ 0) :
    ∃ (d : I → ℤ) (C : ℤ), (∀ i, 2 ≤ d i) ∧ 0 < C ∧
      ∀ L, C ≤ L → L ≤ F*C → ∀ s : Set I,
        CurveArises d s L ↔ ¬LinearIndependent ℚ (fun i : s => v i) := by
  obtain ⟨m,C,hm,hc,h⟩ := intervalForAll (F:=3*F) (by omega) v hv
  refine ⟨gap m,C,fun i => by unfold gap; linarith [hm i],hc,?_⟩
  intro L hl hu s
  have hh : 3*L ≤ 3*F*C := by linarith
  exact ⟨fun he => (h (3*L) (by omega) hh s).mp (curveToSurface hm he),
    fun he => surfaceToCurve hm ((h L hl (by omega) s).mpr he)⟩

end
end FiniteHodge
