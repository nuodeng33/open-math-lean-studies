module

public import StructureCompetition.CubicTransition.ProfilesLimits

/-!
# The critical level and the interface to the spacing theorem

The analytic threshold exists precisely below the drift boundary.
The finite edge asymptotics remain explicit hypotheses of the final
applications.
-/

@[expose] public section

namespace StructureCompetition.CubicTransition

open Filter Topology Set MeasureTheory Spacing

variable {t α c x v : ℝ}

theorem critical_family (ht : 1 ≤ t) (hα : α < 1/t) :
    Family 0 (criticalG t α) := by
  have ht0 : 0 < t := by linarith
  refine ⟨fun _ hc _ hx => criticalG_pos ht α hc hx, criticalG_cont ht α,
    fun _ hx => (criticalG_strict ht α hx).monotoneOn, critical_total_strictAnti ht α, ?_, ?_⟩
  · have h : ∀ᶠ c in 𝓝[>] (0:ℝ), 1 < total (criticalG t α c) := by
      rcases lt_or_ge 0 α with hp|hp
      · have he : 1 < 1/(t*α) := (one_lt_div (mul_pos ht0 hp)).mpr
          ((lt_div_iff₀' ht0).mp hα)
        exact (critical_total_small_positive ht hp).eventually (lt_mem_nhds he)
      · exact (critical_total_small_nonpos ht hp).eventually_gt_atTop _
    obtain ⟨d, hd, he⟩ := ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and h).exists
    exact ⟨d, hd, he⟩
  · exact ((eventually_gt_atTop (0:ℝ)).and
      ((critical_total_large ht α).eventually_lt_const zero_lt_one)).exists

theorem critical_level_unique (ht : 1 ≤ t) (hα : α < 1/t) :
    ∃! c : ℝ, 0 < c ∧ (∫ x in (0:ℝ)..1, (criticalG t α c x)⁻¹) = 1 :=
  (critical_family ht hα).exists_unique_level

/-- Once tα ≥ 1, the reciprocal integral lies strictly below one at
all positive levels. -/
theorem critical_total_lt_one (ht : 1 ≤ t) (hα : 1/t ≤ α) (hc : 0 < c) :
    total (criticalG t α c) < 1 := by
  have ht0 : 0 < t := by linarith
  have hp := Real.rpow_pos_of_pos hc (1/(t+1))
  have h := gaugeBranch_strict ht α (show (0:ℝ) ∈ Ici (0:ℝ) from le_rfl) hp.le hp
  rw [gaugeBranch_zero ht] at h
  have hm := ((div_le_iff₀' ht0).mp hα).trans (le_max_left (t*α) 0)
  exact (critical_total_bounds ht α hc).2.trans_lt
    (inv_lt_one_of_one_lt₀ (hm.trans_lt h))

theorem critical_level_iff (ht : 1 ≤ t) (α : ℝ) :
    (∃ c, IsLevel 0 (criticalG t α) c) ↔ α < 1/t := by
  constructor
  · rintro ⟨c, hc, he⟩
    exact lt_of_not_ge fun h => (critical_total_lt_one ht h hc).ne he
  · exact fun h => (critical_family ht h).exists_unique_level.exists

variable {P : Problem}

theorem critical_assumptions (hf : Fine P) (ht : 1 ≤ t) (hα : α < 1/t)
    (hl : SequentialLaw P (criticalL t α)) (hbig : LongGapLaw P) :
    Assumptions P 0 (criticalG t α) :=
  Assumptions.of_edge_limits hf (critical_family ht hα) hl hbig
    (fun _ hc _ hx _ hv => critical_thresholds ht α hc hx hv)

theorem critical_spacing (hf : Fine P) (ht : 1 ≤ t) (hα : α < 1/t)
    (hl : SequentialLaw P (criticalL t α)) (hbig : LongGapLaw P) :
    ∃ c : ℝ, IsLevel 0 (criticalG t α) c ∧
      (∀ d, IsLevel 0 (criticalG t α) d → d = c) ∧ Tendsto P.optimum atTop (𝓝 c) ∧
      ∀ M : ℕ → Menu, (∀ᶠ N in atTop, P.Valid N (M N)) →
        Tendsto (fun N => P.value N (M N)) atTop (𝓝 c) →
          Tendsto (fun N => ((M N).r:ℝ)/P.k N) atTop (𝓝 1) ∧
          TendstoUniformly (fun N => (M N).empirical) (distribution (criticalG t α c)) atTop := by
  obtain ⟨c, hc, hu, _, hv, hm⟩ := spacing (critical_assumptions hf ht hα hl hbig)
  exact ⟨c, hc, hu, hv, hm⟩

end StructureCompetition.CubicTransition
