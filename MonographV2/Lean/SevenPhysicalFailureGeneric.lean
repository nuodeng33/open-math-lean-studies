import Mathlib.MeasureTheory.Measure.Prod
open Set
open scoped ENNReal
namespace ChapterSixVolume
noncomputable section
universe u v w r
theorem physical_failure_indicator_generic {X : Type u} {Y : Type v}
    {I : Type w} {J : Type r} (S : Set X) (C : I → J → Set X)
    (F : Set Y) (x : X) (z : Y) (i : I) (j : J)
    (h : z ∉ F → x ∈ C i j) :
    (S \ ⋃ i', ⋃ j', C i' j').indicator (fun _ : X => (1 : ℝ≥0∞)) x ≤
      F.indicator (fun _ : Y => (1 : ℝ≥0∞)) z := by
  by_cases hz : z ∈ F
  · rw [Set.indicator_of_mem hz]
    by_cases hx : x ∈ S \ ⋃ i', ⋃ j', C i' j'
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      exact zero_le
  · have hx : x ∉ S \ ⋃ i', ⋃ j', C i' j' := by
      intro hx
      exact hx.2 (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, h hz⟩⟩)
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hz]
#print axioms physical_failure_indicator_generic
end
end ChapterSixVolume
