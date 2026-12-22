module

public import StructureCompetition.CubicTransition.ProfilesConstants

/-!
# Passing bounded profile limits through the unit-interval integral

We use a single constant bound and pointwise convergence on the closed
interval. Each input profile need only be continuous there eventually.
-/

@[expose] public section

namespace StructureCompetition.CubicTransition

open Filter Topology Set MeasureTheory Spacing

theorem unit_integral_limit {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {F : ι → ℝ → ℝ} {f : ℝ → ℝ} (B : ℝ)
    (hc : ∀ᶠ i in l, ContinuousOn (F i) (Icc (0:ℝ) 1))
    (hb : ∀ᶠ i in l, ∀ x ∈ Icc (0:ℝ) 1, |F i x| ≤ B)
    (ht : ∀ x ∈ Icc (0:ℝ) 1, Tendsto (fun i => F i x) l (𝓝 (f x))) :
    Tendsto (fun i => ∫ x in (0:ℝ)..1, F i x) l (𝓝 (∫ x in (0:ℝ)..1, f x)) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => B) ?_ ?_ intervalIntegrable_const ?_
  · rw [uIoc_of_le zero_le_one]
    exact hc.mono fun _ h => (h.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · rw [uIoc_of_le zero_le_one]
    filter_upwards [hb] with i hi
    exact ae_of_all _ fun x hx => by rw [Real.norm_eq_abs]; exact hi x (Ioc_subset_Icc_self hx)
  · rw [uIoc_of_le zero_le_one]
    exact ae_of_all _ fun x hx => ht x (Ioc_subset_Icc_self hx)

end StructureCompetition.CubicTransition
