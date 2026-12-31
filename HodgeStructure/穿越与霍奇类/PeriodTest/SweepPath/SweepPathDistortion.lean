import SweepPathNet

namespace SweepPath
open Set Metric Topology Filter
variable {J Y X : Type*} [MetricSpace Y] [CompactSpace Y] [Infinite J]
    [MetricSpace X] (a : J → unitInterval → Y) (z : unitInterval → Y)

/-- An output for each strategy cannot be replaced, at arbitrary accuracy,
by a distance to a set if all strategies share one continuous test curve. -/
theorem price_error (sw : Sweeps a) (hz : Continuous z)
    {b : ℝ} (hit : ∀ j, ∃ t, b ≤ dist (z t) (a j t))
    (f : unitInterval → X) (hf : Continuous f) (S : J → Set X)
    {r : ℝ} (good : ∀ j t, |dist (z t) (a j t) - infDist (f t) (S j)| ≤ r) :
    b ≤ 2*r := by
  by_contra! hs
  let ε := (b-2*r)/2
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨δ,hd,hf'⟩ := uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous hf) ε he
  obtain ⟨j,hj⟩ := (near_time a sw z hz he hd).exists
  obtain ⟨t,ht⟩ := hit j
  obtain ⟨s,hst,h'⟩ := hj t
  have hu := (lipschitz_infDist_pt (S j)).dist_le_mul (f s) (f t)
  simp only [NNReal.coe_one,one_mul,Real.dist_eq] at hu
  have hu' := abs_lt.mp (hu.trans_lt (hf' hst))
  have gl := (abs_le.mp (good j t)).2
  have gr := (abs_le.mp (good j s)).1
  unfold ε at h' hu'
  linarith

theorem cost_quarter (sw : Sweeps a) (hz : Continuous z)
    (hit : ∀ j, ∃ t, dist (z t) (a j t) = 1/2)
    (f : unitInterval → X) (hf : Continuous f) (S : J → Set X)
    {r : ℝ} (good : ∀ j t, |dist (z t) (a j t) - infDist (f t) (S j)| ≤ r) :
    1/4 ≤ r := by
  have h := price_error a z sw hz (b:=1/2)
    (fun j => (hit j).imp fun _ h => le_of_eq h.symm) f hf S good
  linarith

omit [CompactSpace Y] [Infinite J] in
theorem attainable_quarter (cap : ∀ j t, dist (z t) (a j t) ≤ 1/2) :
    ∃ (f : unitInterval → ℝ) (S : J → Set ℝ), Continuous f ∧
      ∀ j t, |dist (z t) (a j t) - infDist (f t) (S j)| ≤ 1/4 := by
  refine ⟨fun _ => 0,fun _ => {1/4},continuous_const,fun j t => ?_⟩
  rw [infDist_singleton,Real.dist_eq]
  norm_num
  exact abs_le.mpr ⟨by linarith [dist_nonneg (x:=z t) (y:=a j t)],by linarith [cap j t]⟩

end SweepPath
