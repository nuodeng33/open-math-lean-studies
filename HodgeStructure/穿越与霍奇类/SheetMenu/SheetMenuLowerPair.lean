import SheetMenuDist

namespace SheetMenu

open Set StructureCompetition

variable {X V I : Type*} [MetricSpace X] {S : I → Set X} {p : V → X}
    {R : Set (X × X)} {G : SimpleGraph V}

theorem split {δ : ℝ} (hc : Compatible S R) (hs : ∀ h, (S h).Nonempty)
    (hd : Separated p G R δ) {u v : V} (e : G.Adj u v) (i : I)
    (hu : strategyErr S i (p u) < δ) (hv : strategyErr S i (p v) < δ) : False := by
  obtain ⟨x,hx,hux⟩ := row_lt (hs i) hu
  obtain ⟨y,hy,hvy⟩ := row_lt (hs i) hv
  have hxy : (x,y) ∈ R := hc i x y hx hy
  have hle := (hd _ _ e).trans (Metric.infDist_le_dist_of_mem hxy)
  rw [Prod.dist_eq] at hle
  exact (not_le_of_gt (max_lt hux hvy)) hle

end SheetMenu
