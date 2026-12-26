import VolumeCDF
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

open Set MeasureTheory
open scoped ENNReal
namespace ChapterSixVolume
noncomputable section

/-- The exact weight-two radius in the paper, with t=50|gamma|. -/
def sixRadius (t : ℝ) (z : SixData) : ℝ :=
  max (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 13 =>
      |z.1 i| ^ (((i.val+1 : ℕ) : ℝ)⁻¹)))
    (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 11 =>
      (|z.2 i|/t) ^ (((i.val+3 : ℕ) : ℝ)⁻¹)))

theorem sixRadius_nonneg (t : ℝ) (z : SixData) : 0 ≤ sixRadius t z := by
  unfold sixRadius
  apply le_max_of_le_left
  have h := Finset.le_sup' (f := fun i : Fin 13 =>
      |z.1 i| ^ (((i.val+1 : ℕ) : ℝ)⁻¹)) (Finset.mem_univ (0:Fin 13))
  exact le_trans (Real.rpow_nonneg (abs_nonneg _) _) h

theorem sixRadius_continuous (t : ℝ) : Continuous (sixRadius t) := by
  unfold sixRadius
  apply Continuous.max
  · apply Continuous.finset_sup'_apply Finset.univ_nonempty
    intro i _
    exact (Real.continuous_rpow_const (by positivity)).comp (by fun_prop)
  · apply Continuous.finset_sup'_apply Finset.univ_nonempty
    intro i _
    exact (Real.continuous_rpow_const (by positivity)).comp (by fun_prop)

theorem sixRadius_event {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) :
    {z : SixData | sixRadius t z ≤ x} = sixRadiusEvent t x := by
  ext z
  change max
    (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 13 => |z.1 i| ^ (((i.val+1:ℕ):ℝ)⁻¹)))
    (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 11 => (|z.2 i|/t) ^ (((i.val+3:ℕ):ℝ)⁻¹))) ≤ x ↔
      z ∈ sixRadiusEvent t x
  rw [max_le_iff, Finset.sup'_le_iff, Finset.sup'_le_iff]
  simp only [Finset.mem_univ, true_implies, sixRadiusEvent, mem_prod, rowEvent, mem_ofPred_eq]
  have h1 (i : Fin 13) :
      |z.1 i| ^ (((i.val+1:ℕ):ℝ)⁻¹) ≤ x ↔ |z.1 i| ≤ x^(i.val+1) := by
    rw [Real.rpow_inv_le_iff_of_pos (abs_nonneg _) hx (by positivity), Real.rpow_natCast]
  have h2 (i : Fin 11) :
      (|z.2 i|/t) ^ (((i.val+3:ℕ):ℝ)⁻¹) ≤ x ↔
        |z.2 i| ≤ t*x^(i.val+3) := by
    rw [Real.rpow_inv_le_iff_of_pos (div_nonneg (abs_nonneg _) ht.le) hx (by positivity),
      Real.rpow_natCast, div_le_iff₀ ht, mul_comm]
  simp only [h1,h2]

theorem sixRadiusCDF_actual_small {t x : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    sixDataLaw {z | sixRadius t z ≤ x} = ENNReal.ofReal (t^11*x^179) := by
  rw [sixRadius_event ht hx, sixRadiusCDF_small ht.le ht1 hx hx1]

theorem sixRadiusCDF_actual_large {t x : ℝ} (ht : 0 < t) (hx : 1 ≤ x) :
    sixDataLaw {z | sixRadius t z ≤ x} =
      ∏ i : Fin 11, ENNReal.ofReal (min 1 (t*x^(i.val+3))) := by
  rw [sixRadius_event ht (le_trans (by norm_num) hx), sixRadiusCDF_large ht.le hx]

#print axioms sixRadiusCDF_actual_small
#print axioms sixRadiusCDF_actual_large
end
end ChapterSixVolume
