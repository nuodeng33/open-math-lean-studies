module

public import StructureCompetition.CubicTransition.ProfilesFixedBasic

/-!
# Uniform bounds, endpoint values and strict feasibility

A balanced split supplies a positive lower bound. The upper bound
continues to hold at a zero weight, and at either endpoint the bound
is approached by spending almost the entire length on the other side.
-/

@[expose] public section

namespace StructureCompetition.CubicTransition

open Filter Topology Set MeasureTheory Spacing

variable {t ζ x h s : ℝ}

lemma fixed_height_le (ht : 1 ≤ t) (hζ : ζ ∈ Ico (0:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) 1) (hf : h ∈ fixedFeasible t ζ x) : h ≤ fixedCap t ζ := by
  obtain ⟨hh, s, hs, hF⟩ := hf
  have h₁ : fixedTerm t ζ h s ≤ 1 ∨ fixedTerm t ζ h (1-s) ≤ 1 := by
    by_contra! hb
    have h₂ := mul_le_mul_of_nonneg_left hb.1.le hx.1
    have h₃ := mul_le_mul_of_nonneg_left hb.2.le (sub_nonneg.mpr hx.2)
    unfold fixedObjective at hF
    rcases hx.1.eq_or_lt with he|hp
    · rw [← he] at hF
      linarith [hb.2]
    · linarith [mul_lt_mul_of_pos_left hb.1 hp]
  rcases h₁ with h|h
  · exact (le_div_iff₀ hs.1).mpr (mul_le_of_le_one_right hh hs.2.le) |>.trans
      ((fixedTerm_le_one_iff ht hζ hh hs.1).mp h)
  · have hs' := sub_pos.mpr hs.2
    exact (le_div_iff₀ hs').mpr (mul_le_of_le_one_right hh (sub_le_self _ hs.1.le)) |>.trans
      ((fixedTerm_le_one_iff ht hζ hh hs').mp h)

lemma fixed_half_feasible (ht : 1 ≤ t) (hζ : ζ ∈ Ico (0:ℝ) 1)
    (_hx : x ∈ Icc (0:ℝ) 1) : fixedCap t ζ / 2 ∈ fixedFeasible t ζ x := by
  have hh := (half_pos (fixedCap_pos t hζ)).le
  have hb : fixedTerm t ζ (fixedCap t ζ / 2) (1/2) ≤ 1 := by
    apply (fixedTerm_le_one_iff ht hζ hh (by norm_num : (0:ℝ) < 1/2)).mpr
    exact le_of_eq (by ring)
  refine ⟨hh, 1/2, ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [fixedObjective, show (1:ℝ)-1/2 = 1/2 by norm_num]
  linarith

lemma fixedH_ge_of_feasible (ht : 1 ≤ t) (hζ : ζ ∈ Ico (0:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) 1) (hf : h ∈ fixedFeasible t ζ x) : h ≤ fixedH t ζ x :=
  le_csSup ⟨fixedCap t ζ, fun _ h' => fixed_height_le ht hζ hx h'⟩ hf

theorem fixedH_bounds (ht : 1 ≤ t) (hζ : ζ ∈ Ico (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    (1-ζ) ^ t / 2 ≤ fixedH t ζ x ∧ fixedH t ζ x ≤ (1-ζ) ^ t := by
  have hh := fixed_half_feasible ht hζ hx
  exact ⟨fixedH_ge_of_feasible ht hζ hx hh, csSup_le ⟨_, hh⟩
    (fun _ h => fixed_height_le ht hζ hx h)⟩

lemma fixedH_pos (ht : 1 ≤ t) (hζ : ζ ∈ Ico (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    0 < fixedH t ζ x :=
  (half_pos (fixedCap_pos t hζ)).trans_le (fixedH_bounds ht hζ hx).1

theorem fixedH_reflect (t ζ x : ℝ) : fixedH t ζ (1-x) = fixedH t ζ x := by
  have hf (u : ℝ) : fixedFeasible t ζ u ⊆ fixedFeasible t ζ (1-u) := by
    rintro h ⟨hh, s, hs, hF⟩
    refine ⟨hh, 1-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
    unfold fixedObjective at *
    rw [sub_sub_cancel, sub_sub_cancel, add_comm]
    exact hF
  have he := hf (1-x)
  rw [sub_sub_cancel] at he
  exact congrArg sSup (Set.Subset.antisymm he (hf x))

theorem fixedH_endpoints (ht : 1 ≤ t) (hζ : ζ ∈ Ico (0:ℝ) 1) :
    fixedH t ζ 0 = (1-ζ) ^ t ∧ fixedH t ζ 1 = (1-ζ) ^ t := by
  have he : fixedH t ζ 1 = fixedCap t ζ := by
    refine le_antisymm (fixedH_bounds ht hζ unit_right).2 ?_
    by_contra! h
    obtain ⟨y, hy, hy'⟩ := exists_between h
    have hy0 := (fixedH_pos ht hζ unit_right).trans hy
    have hp := fixedCap_pos t hζ
    obtain ⟨s, hs, hs'⟩ := exists_between ((div_lt_one hp).mpr hy')
    have hs0 := (div_pos hy0 hp).trans hs
    have hF := (fixedTerm_le_one_iff ht hζ hy0.le hs0).mpr
      ((div_le_iff₀ hs0).mpr ((div_lt_iff₀ hp).mp hs |>.le.trans_eq (mul_comm _ _)))
    apply hy.not_ge
    exact fixedH_ge_of_feasible ht hζ unit_right ⟨hy0.le, s, ⟨hs0, hs'⟩, by simpa [fixedObjective] using hF⟩
  have hz := fixedH_reflect t ζ 0
  rw [sub_zero] at hz
  exact ⟨hz.symm.trans he, he⟩

/-- Below H one can impose a *strict* objective inequality. -/
theorem fixedH_slack (ht : 1 ≤ t) (hζ : ζ ∈ Ico (0:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) 1) (hh : 0 ≤ h) (hlt : h < fixedH t ζ x) :
    ∃ s ∈ Ioo (0:ℝ) 1, fixedObjective t ζ x h s < 1 := by
  obtain ⟨u, ⟨hu, s, hs, hf⟩, hhu⟩ := exists_lt_of_lt_csSup
    ⟨_, fixed_half_feasible ht hζ hx⟩ hlt
  exact ⟨s, hs, (fixedObjective_strict ht hζ.1 hx hs hh hu hhu).trans_le hf⟩

theorem fixedH_gt_of_strict (ht : 1 ≤ t) (hζ : ζ ∈ Ico (0:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) 1) (hh : 0 ≤ h) (hs : s ∈ Ioo (0:ℝ) 1)
    (hf : fixedObjective t ζ x h s < 1) : h < fixedH t ζ x := by
  have hc : Tendsto (fun u => fixedObjective t ζ x u s) (𝓝[>] h) (𝓝 (fixedObjective t ζ x h s)) :=
    tendsto_fixedObjective ht hs tendsto_const_nhds tendsto_const_nhds
      (tendsto_id.mono_left nhdsWithin_le_nhds) tendsto_const_nhds
  obtain ⟨u, hu, hf'⟩ := ((show ∀ᶠ u in 𝓝[>] h, h < u from self_mem_nhdsWithin).and
    (hc.eventually_lt_const hf)).exists
  exact hu.trans_le (fixedH_ge_of_feasible ht hζ hx ⟨hh.trans hu.le, s, hs, hf'.le⟩)

lemma fixedH_min_le (ht : 1 ≤ t) (hζ : ζ ∈ Ico (0:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) 1) (hs : s ∈ Ioo (0:ℝ) 1) :
    1 ≤ fixedObjective t ζ x (fixedH t ζ x) s :=
  le_of_not_gt (fun h => (fixedH_gt_of_strict ht hζ hx (fixedH_pos ht hζ hx).le hs h).false)

end StructureCompetition.CubicTransition
