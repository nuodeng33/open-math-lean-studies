import SweepPathSync

/-! Compactness turns a cofinite crossing condition into uniform
approximation after a small change of the observation time. -/
namespace SweepPath
open Set Metric Filter Topology
variable {J Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (a : J → unitInterval → Y)

theorem net (sw : Sweeps a) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ j in cofinite, ∀ x : unitInterval × Y, ∃ y ∈ sheet a j, dist y x < δ := by
  obtain ⟨F,_,hf,h⟩ := (isCompact_univ (X := unitInterval × Y)).finite_cover_balls (half_pos hd)
  have hs : ∀ᶠ j in cofinite, ∀ u ∈ F, (sheet a j ∩ ball u (δ/2)).Nonempty :=
    hf.eventually_all.mpr fun u _ =>
      sw _ isOpen_ball ⟨u,mem_ball_self (half_pos hd)⟩
  filter_upwards [hs] with j hj x
  obtain ⟨u,hu,hx⟩ := mem_iUnion₂.mp (h (mem_univ x))
  obtain ⟨y,hy,hy'⟩ := hj u hu
  exact ⟨y,hy,lt_of_le_of_lt (dist_triangle_right y x u)
    (by linarith [mem_ball.mp hy',mem_ball.mp hx])⟩

theorem near_time (sw : Sweeps a) (z : unitInterval → Y) (hz : Continuous z)
    {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ j in cofinite, ∀ t, ∃ s, dist s t < δ ∧ dist (z s) (a j s) < ε := by
  obtain ⟨r,hr,hz'⟩ := uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hz) (ε/2) (half_pos he)
  have ho : 0 < min (min δ r) (ε/2) := lt_min (lt_min hd hr) (half_pos he)
  filter_upwards [net a sw ho] with j hj t
  obtain ⟨_,⟨s,rfl⟩,hs⟩ := hj (t,z t)
  rw [Prod.dist_eq,max_lt_iff] at hs
  have h₁ : dist s t < min (min δ r) (ε/2) := hs.1
  have h₂ : dist (a j s) (z t) < min (min δ r) (ε/2) := hs.2
  obtain ⟨hsd,hsr⟩ := lt_min_iff.mp (lt_min_iff.mp h₁).1
  exact ⟨s,hsd,lt_of_le_of_lt (dist_triangle_right _ _ (z t))
    (by linarith [hz' hsr,(lt_min_iff.mp h₂).2])⟩

end SweepPath
