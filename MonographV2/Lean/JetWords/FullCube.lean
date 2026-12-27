import WeightedBoxes
import VolumeCDF

/-! A measurable set of successes suffices even if the full circuit image
has no measurability proof. The normalization includes all free entries. -/
open Set MeasureTheory Polynomial MultiplicationBudget ChapterSixVolume
open scoped ENNReal BigOperators
namespace JetWords.Cube
noncomputable section

def full (n : ℕ) : Set (Fin n → ℝ) := univ.pi (fun _ => Icc (-1 : ℝ) 1)

theorem volume_full (n : ℕ) : volume (full n) = (2 : ℝ≥0∞)^n := by
  unfold full
  rw [volume_pi_pi]
  norm_num [Real.volume_Icc, Finset.prod_const, Fintype.card_fin]

theorem normalized (n : ℕ) :
    cubeLaw (Fin n) = ((1/2 : ℝ≥0∞)^n) • volume.restrict (full n) := by
  unfold cubeLaw
  apply Measure.pi_eq
  intro s hs
  rw [smul_apply, Measure.restrict_apply (MeasurableSet.univ_pi hs)]
  unfold full
  rw [← Set.pi_inter_distrib, volume_pi_pi]
  simp_rw [unitLaw, smul_apply, Measure.restrict_apply (hs _), smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  simp [Fintype.card_fin]

theorem mass (n : ℕ) {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) :
    cubeLaw (Fin n) S = volume (S ∩ full n) / volume (full n) := by
  rw [normalized, smul_apply, Measure.restrict_apply hS, smul_eq_mul, volume_full,
    one_div, ENNReal.div_eq_inv_mul, ENNReal.inv_pow]

theorem centered_full (r : ℕ) : centeredRowsBox r 1 = full (r-1) := by
  rw [centeredRowsBox_one]
  ext x
  change (∀ i, |x i| ≤ 1) ↔ x ∈ univ.pi (fun _ => Icc (-1:ℝ) 1)
  rw [Set.mem_univ_pi]
  exact forall_congr' fun _ => abs_le

theorem measurable_lower (r m : ℕ) (c : ℝ) {S : Set (Fin (r-1) → ℝ)}
    (hS : MeasurableSet S) (hc : c < ((cubeLaw (Fin (r-1))) S).toReal)
    (hs : ∀ x ∈ S, Computes (inputs ℝ) m (centeredPoly r x)) :
    ∀ L : ℝ, 0 < L → c < (coverageFraction r m (centeredRowsBox r L)).toReal := by
  apply (all_scales_iff_unit r m c).mpr
  rw [centered_full]
  refine hc.trans_le (ENNReal.toReal_mono ?_ ?_)
  · apply ne_of_lt
    apply lt_of_le_of_lt _ ENNReal.one_lt_top
    unfold coverageFraction
    have sub : coveredRows r m (full (r-1)) ⊆ full (r-1) := fun _ h => h.1
    exact (ENNReal.div_le_div_right (measure_mono sub) _).trans ENNReal.div_self_le_one
  · rw [mass _ hS, coverageFraction]
    have hsub : S ∩ full (r-1) ⊆ coveredRows r m (full (r-1)) :=
      fun x hx => ⟨hx.2, hs x hx.1⟩
    exact ENNReal.div_le_div_right (measure_mono hsub) _

#print axioms normalized
#print axioms mass
#print axioms measurable_lower
end
end JetWords.Cube
