import SheetMenuBase

namespace SheetMenu

open Set StructureCompetition

variable {X V I : Type*} [MetricSpace X] {S : I → Set X} {p : V → X}
    {R : Set (X × X)} {G : SimpleGraph V}

theorem row_lt {i : I} {x : X} {δ : ℝ} (hs : (S i).Nonempty)
    (hd : strategyErr S i x < δ) : ∃ y ∈ S i, dist x y < δ := by
  rw [strategyErr_eq_infDist_S] at hd
  exact (Metric.infDist_lt_iff hs).mp hd

theorem row_zero {i : I} {x : X} (h : x ∈ S i) : strategyErr S i x = 0 := by
  refine le_antisymm ?_ (strategyErr_nonneg ..)
  rw [strategyErr_eq_infDist_S]
  exact (Metric.infDist_le_dist_of_mem h).trans_eq (dist_self _)

end SheetMenu
