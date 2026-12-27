import JetWords.FullCube
import JetWords.Regions.Link11
import JetWords.Regions.Link02

-- JetWords.SevenUnit.lean
section

open Set MeasureTheory Polynomial MultiplicationBudget ChapterSixVolume
open scoped ENNReal BigOperators
namespace JetWords.Seven
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

theorem raw_is_centered (y : Fin 43 → ℝ) :
    sevenRawMonomial (sevenOriginalCoefficients y) = centeredPoly 44 y := by
  let f := fun i : ℕ => C (sevenOriginalCoefficients y i) * X ^ i
  have h : ∑ i ∈ Finset.range 43, f i = ∑ i : Fin 43, C (y i) * X ^ i.val := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    simp only [f, sevenOriginalCoefficients, dite_eq_left i.isLt]
  obtain ⟨h44,h43⟩ := sevenOriginalCoefficients_top y
  have p : f 43 = 0 := by simp [f,h43]
  have q : f 44 = X^44 := by simp [f,h44]
  change ∑ i ∈ Finset.range 45, f i = X^44 + ∑ i : Fin 43, C (y i) * X ^ i.val
  rw [Finset.sum_range_succ, Finset.sum_range_succ, h, p, q, add_zero, add_comm]

theorem full_volume_from_successes {S : Set (Fin 43 → ℝ)}
    (hS : MeasurableSet S) (hc : (982722/1000000 : ℝ) < (cubeLaw (Fin 43) S).toReal)
    (hs : ∀ y ∈ S, Computes (inputs ℝ) 7
      (sevenRawMonomial (sevenOriginalCoefficients y))) :
    ∀ L : ℝ, 0 < L →
      (982722/1000000 : ℝ) < (coverageFraction 44 7 (centeredRowsBox 44 L)).toReal := by
  apply Cube.measurable_lower 44 7 _ hS hc
  intro y hy
  rw [← raw_is_centered]
  exact hs y hy

#print axioms raw_is_centered
#print axioms full_volume_from_successes
end
end JetWords.Seven
end
