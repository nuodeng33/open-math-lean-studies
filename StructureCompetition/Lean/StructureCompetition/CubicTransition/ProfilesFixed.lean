module

public import StructureCompetition.CubicTransition.ProfilesFixedMinimum

/-!
# Continuity and spacing in the fixed-fold regime

The height is jointly continuous in the fold ζ and position x,
including x=0, x=1 and ζ=0. The linear spacing theorem then gives
the integral constant and the uniform limiting empirical CDF.
-/

@[expose] public section

namespace StructureCompetition.CubicTransition

open Filter Topology Set MeasureTheory Spacing

variable {t ζ x h s : ℝ}

theorem tendsto_fixedH {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (ht : 1 ≤ t) (hζ : ζ ∈ Ico (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1)
    {Z X : ι → ℝ} (hz : Tendsto Z l (𝓝 ζ)) (hx' : Tendsto X l (𝓝 x))
    (hZ : ∀ᶠ i in l, Z i ∈ Ico (0:ℝ) 1)
    (hX : ∀ᶠ i in l, X i ∈ Icc (0:ℝ) 1) :
    Tendsto (fun i => fixedH t (Z i) (X i)) l (𝓝 (fixedH t ζ x)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    rcases lt_or_ge a 0 with hn|hn
    · filter_upwards [hZ, hX] with i hi hi'
      exact hn.trans (fixedH_pos ht hi hi')
    obtain ⟨s, hs, hf⟩ := fixedH_slack ht hζ hx hn ha
    have hc := tendsto_fixedObjective ht hs hz hx'
      (tendsto_const_nhds (x := a)) tendsto_const_nhds
    filter_upwards [hZ, hX, hc.eventually_lt_const hf] with i hi hi' he
    exact fixedH_gt_of_strict ht hi hi' hn hs he
  · intro a ha
    by_cases hi : x ∈ Ioo (0:ℝ) 1
    · obtain ⟨u, hu, hu'⟩ := exists_between ha
      have hp := (fixedH_pos ht hζ hx).trans hu
      have hf : u ∉ fixedFeasible t ζ x := fun h => hu.not_ge (fixedH_ge_of_feasible ht hζ hx h)
      have hev := fixedFeasible_eventually_not ht hi hp hz hx' tendsto_const_nhds
        (hZ.mono fun _ hh => hh.1) hX hf
      filter_upwards [hZ, hX, hev] with i hi hi' he
      refine lt_of_le_of_lt (le_of_not_gt ?_) hu'
      intro hu
      obtain ⟨s, hs, hle⟩ := fixedH_slack ht hi hi' hp.le hu
      exact he ⟨hp.le, s, hs, hle.le⟩
    · have he : x = 0 ∨ x = 1 := by
        simp only [mem_Ioo, not_and_or, not_lt] at hi
        exact hi.imp (fun h => le_antisymm h hx.1) (fun h => le_antisymm hx.2 h)
      have hh : (1-ζ)^t < a := by
        rcases he with rfl|rfl
        · rwa [← (fixedH_endpoints ht hζ).1]
        · rwa [← (fixedH_endpoints ht hζ).2]
      have hc := (hz.const_sub 1).rpow_const (Or.inr (by linarith : 0 ≤ t))
      filter_upwards [hZ, hX, hc.eventually_lt_const hh] with i hi hi' he
      exact (fixedH_bounds ht hi hi').2.trans_lt he

theorem fixedH_joint (ht : 1 ≤ t) :
    ContinuousOn (Function.uncurry (fixedH t)) (Ico (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) := by
  intro p hp
  let D := Ico (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
  have hd : Tendsto (fun z : ℝ × ℝ => z) (𝓝[D] p) (𝓝 p) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hm : ∀ᶠ z in 𝓝[D] p, z ∈ D := self_mem_nhdsWithin
  exact tendsto_fixedH ht hp.1 hp.2 hd.fst_nhds hd.snd_nhds
    (hm.mono fun _ h => h.1) (hm.mono fun _ h => h.2)

theorem fixedH_positive (ht : 1 ≤ t) (hζ : ζ ∈ Ico (0:ℝ) 1) :
    Positive (fixedH t ζ) :=
  ⟨fun _ hx => fixedH_pos ht hζ hx,
    (fixedH_joint ht).comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ hx => ⟨hζ, hx⟩)⟩

noncomputable def fixedJ (t ζ : ℝ) := ∫ x in (0:ℝ)..1, fixedH t ζ x

theorem fixedJ_pos (ht : 1 ≤ t) (hζ : ζ ∈ Ico (0:ℝ) 1) : 0 < fixedJ t ζ :=
  (linear_level (fixedH_positive ht hζ)).1

theorem fixed_assumptions {P : Problem} (hf : Fine P) (ht : 1 ≤ t)
    (hζ : ζ ∈ Ico (0:ℝ) 1)
    (hl : SequentialLaw P (fun v x => v * fixedH t ζ x)) (hbig : LongGapLaw P) :
    Assumptions P 0 (linearGauge (fixedH t ζ)) :=
  linear_assumptions hf (fixedH_positive ht hζ) hl hbig

theorem fixed_spacing {P : Problem} (hf : Fine P) (ht : 1 ≤ t)
    (hζ : ζ ∈ Ico (0:ℝ) 1)
    (hl : SequentialLaw P (fun v x => v * fixedH t ζ x)) (hbig : LongGapLaw P) :
    Tendsto P.optimum atTop (𝓝 (fixedJ t ζ)) ∧
    ∀ M : ℕ → Menu, (∀ᶠ N in atTop, P.Valid N (M N)) →
      Tendsto (fun N => P.value N (M N)) atTop (𝓝 (fixedJ t ζ)) →
        Tendsto (fun N => ((M N).r:ℝ)/P.k N) atTop (𝓝 1) ∧
        TendstoUniformly (fun N => (M N).empirical)
          (fun x => (∫ u in (0:ℝ)..min 1 (max 0 x), fixedH t ζ u) / fixedJ t ζ) atTop :=
  linear_spacing hf (fixedH_positive ht hζ) hl hbig

end StructureCompetition.CubicTransition
