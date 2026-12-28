module

public import StructureCompetition.CubicTransition.ProfilesBase

/-!
# Optimal allocation of a shared length

The two-weight Hölder bound follows by convexity with weights u/(u+v)
and v/(u+v). When one spectral weight vanishes, strictly positive
lengths still approximate the infimum with their sum fixed.
-/

@[expose] public section

namespace StructureCompetition.CubicTransition

open Filter Topology Set

variable {t x y u v s C : ℝ}

lemma criticalR_reciprocal (ht : 1 ≤ t) : criticalR t * (1+1/t) = 1 := by
  have hp : 0 < t := by linarith
  have hp' : 0 < t+1 := by linarith
  unfold criticalR
  field_simp

private lemma allocation_term (ht : 1 ≤ t) (hx : 0 ≤ x) (hu : 0 < u) (s : ℝ) :
    u/s * (x ^ criticalR t / u) ^ (1+1/t) = x * u^(-(1/t)) / s := by
  rw [Real.div_rpow (by positivity) hu.le, ← Real.rpow_mul hx, criticalR_reciprocal ht,
    Real.rpow_one, Real.rpow_add hu, Real.rpow_one, Real.rpow_neg hu.le]
  have hp := Real.rpow_pos_of_pos hu (1/t)
  by_cases hs : s = 0
  · simp [hs]
  field_simp

private lemma allocation_total (hx : 0 ≤ x) (hs : 0 < s) (t : ℝ) :
    (x/s) ^ (1+1/t) = x ^ (1+1/t) * s^(-(1/t)) / s := by
  rw [Real.div_rpow hx hs.le, Real.rpow_add hs, Real.rpow_one, Real.rpow_neg hs.le]
  ring

/-- Two-weight Hölder inequality, allowing zero spectral weights. -/
theorem critical_weight_lower (ht : 1 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : 0 < u) (hv : 0 < v) :
    (x ^ criticalR t + y ^ criticalR t) ^ (1+1/t) * (u+v)^(-(1/t)) ≤
      x*u^(-(1/t))+y*v^(-(1/t)) := by
  have ht' : 0 < t := by linarith
  have hs := add_pos hu hv
  have hm : u/(u+v) + v/(u+v) = 1 := by rw [← add_div,div_self hs.ne']
  have h := (convexOn_rpow (show 1 ≤ 1+1/t by
    exact le_add_of_nonneg_right (one_div_pos.mpr ht').le)).2
    (show x ^ criticalR t / u ∈ Ici (0:ℝ) from by show 0 ≤ _; positivity)
    (show y ^ criticalR t / v ∈ Ici (0:ℝ) from by show 0 ≤ _; positivity)
    (by positivity) (by positivity) hm
  simp only [smul_eq_mul] at h
  rw [allocation_term ht hx hu, allocation_term ht hy hv,
    show u/(u+v)*(x ^ criticalR t / u) + v/(u+v)*(y ^ criticalR t / v) =
      (x ^ criticalR t + y ^ criticalR t)/(u+v) by field_simp,
    allocation_total (by positivity) hs, ← add_div] at h
  exact (div_le_div_iff_of_pos_right hs).mp h

/-- Exact minimizing lengths for an interior spectral weight. -/
theorem critical_weight_optimal (ht : 1 ≤ t) (hx : x ∈ Ioo (0:ℝ) 1) (hs : 0 < s) :
    let u := s * x ^ criticalR t / criticalM t x
    let v := s * (1-x) ^ criticalR t / criticalM t x
    0 < u ∧ 0 < v ∧ u+v = s ∧
      x*u^(-(1/t))+(1-x)*v^(-(1/t)) = criticalM t x ^ (1+1/t) * s^(-(1/t)) := by
  intro u v
  have hx' := hx.1
  have hy := sub_pos.mpr hx.2
  have hm := criticalM_pos ht (Ioo_subset_Icc_self hx)
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  have he : u+v = s := by
    unfold u v
    rw [← add_div, ← mul_add]
    exact mul_div_cancel_right₀ _ hm.ne'
  refine ⟨hu, hv, he, ?_⟩
  apply (div_left_inj₀ hs.ne').mp
  rw [add_div, ← allocation_term ht hx'.le hu, ← allocation_term ht hy.le hv,
    ← allocation_total hm.le hs,
    show x ^ criticalR t / u = criticalM t x / s by unfold u; field_simp,
    show (1-x) ^ criticalR t / v = criticalM t x / s by unfold v; field_simp,
    ← add_mul, ← add_div, he, div_self hs.ne', one_mul]

private lemma allocation_near_wall (hs : 0 < s) (h : s^(-(1/t)) < C) :
    ∃ a : ℝ, 0 < a ∧ a < s ∧ a^(-(1/t)) < C := by
  have ha : Tendsto (fun a : ℝ => a) (𝓝[<] s) (𝓝 s) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  exact ((ha.eventually_const_lt hs).and
    ((show ∀ᶠ a in 𝓝[<] s, a < s from self_mem_nhdsWithin).and
      ((ha.rpow_const (Or.inl hs.ne')).eventually_lt_const h))).exists

/-- Any strict relaxation of the optimal value admits two strictly
positive lengths, even when a formal optimal length would be zero. -/
theorem critical_weight_slack (ht : 1 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) (hs : 0 < s)
    (h : criticalM t x ^ (1+1/t) * s^(-(1/t)) < C) :
    ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ u+v = s ∧ x*u^(-(1/t))+(1-x)*v^(-(1/t)) < C := by
  rcases hx.1.eq_or_lt with h0|h0
  · rw [← h0, (criticalM_endpoints ht).1, Real.one_rpow, one_mul] at h
    obtain ⟨a,ha,ha',hle⟩ := allocation_near_wall hs h
    exact ⟨s-a, a, sub_pos.mpr ha', ha, sub_add_cancel _ _, by simpa [← h0] using hle⟩
  rcases hx.2.eq_or_lt with h1|h1
  · rw [h1, (criticalM_endpoints ht).2, Real.one_rpow, one_mul] at h
    obtain ⟨a,ha,ha',hle⟩ := allocation_near_wall hs h
    exact ⟨a, s-a, ha, sub_pos.mpr ha', add_sub_cancel _ _, by simpa [h1] using hle⟩
  obtain ⟨hu,hv,he,hval⟩ := critical_weight_optimal ht ⟨h0,h1⟩ hs
  exact ⟨_,_,hu,hv,he,hval.trans_lt h⟩

end StructureCompetition.CubicTransition
