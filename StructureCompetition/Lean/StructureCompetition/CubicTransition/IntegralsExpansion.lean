module

public import StructureCompetition.CubicTransition.IntegralsMoment

/-!
# First-order expansion as the drift increases to 1/t

The exact moment identity reduces the expansion to convergence of
M/G to M. The density 1/G remains bounded near this drift boundary.
No differentiability of the level as a function of drift is needed.
-/

@[expose] public section

namespace StructureCompetition.CubicTransition

open Filter Topology Set MeasureTheory Spacing

variable {t : ℝ} {c : ℝ → ℝ}

private lemma drift_left (ht : 1 ≤ t) :
    Tendsto (fun α : ℝ => t*α) (𝓝[<] (1/t)) (𝓝 1) ∧
      ∀ᶠ α in 𝓝[<] (1/t), 0 < α ∧ 1/2 < t*α := by
  have hp : 0 < t := by linarith
  have hα : Tendsto (fun α : ℝ => α) (𝓝[<] (1/t)) (𝓝 (1/t)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ha := hα.const_mul t
  rw [mul_one_div_cancel hp.ne'] at ha
  exact ⟨ha, (hα.eventually_const_lt (one_div_pos.mpr hp)).and
    (ha.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1))⟩

theorem critical_root_limit (ht : 1 ≤ t)
    (hc : ∀ᶠ α in 𝓝[<] (1/t), IsLevel 0 (criticalG t α) (c α)) :
    Tendsto (fun α => c α ^ (1/(t+1))) (𝓝[<] (1/t)) (𝓝 0) := by
  obtain ⟨ha,hp⟩ := drift_left ht
  have h := (ha.const_sub 1).div_const (t+1)
  rw [sub_self, zero_div] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · exact hc.mono fun _ h' => Real.rpow_nonneg h'.1.le _
  · exact (hp.and hc).mono fun _ h' => critical_root_upper ht h'.1.1.le h'.2

theorem critical_moment_limit (ht : 1 ≤ t)
    (hc : ∀ᶠ α in 𝓝[<] (1/t), IsLevel 0 (criticalG t α) (c α)) :
    Tendsto (fun α => criticalMoment t α (c α)) (𝓝[<] (1/t))
      (𝓝 (2*(t+1)/(2*t+1))) := by
  obtain ⟨ha,hp⟩ := drift_left ht
  have hroot := critical_root_limit ht hc
  rw [← criticalM_integral ht]
  apply unit_integral_limit (F := fun α x => criticalM t x * (criticalG t α (c α) x)⁻¹)
    (f := criticalM t) 4
  · exact hc.mono fun α h => (continuous_criticalM ht).continuousOn.mul
      (criticalG_positive ht α h.1).reciprocal
  · filter_upwards [hc,hp] with α h hα x hx
    have hm := criticalM_pos ht hx
    have hg := criticalG_pos ht α h.1 hx
    have hlo : t*α ≤ criticalG t α (c α) x := by
      rw [criticalG_nonneg_drift ht hα.1.le h.1 hx]
      exact le_add_of_nonneg_left (mul_nonneg (by linarith) (criticalA_pos ht h.1 hx).le)
    rw [abs_of_pos (mul_pos hm (inv_pos.mpr hg)),mul_inv_le_iff₀ hg]
    linarith [(criticalM_bounds ht hx).2,hα.2]
  · intro x hx
    have h := ((hroot.mul_const (criticalM t x)).const_mul (t+1)).add ha
    rw [zero_mul,mul_zero,zero_add] at h
    have hg : Tendsto (fun α => criticalG t α (c α) x) (𝓝[<] (1/t)) (𝓝 1) := by
      apply h.congr'
      filter_upwards [hc,hp] with α hi hα
      exact (criticalG_nonneg_drift ht hα.1.le hi.1 hx).symm
    have hl := (hg.inv₀ one_ne_zero).const_mul (criticalM t x)
    rw [inv_one,mul_one] at hl
    exact hl

/-- The leading coefficient for the positive root of the level. -/
theorem critical_drift_first_order (ht : 1 ≤ t)
    (hc : ∀ᶠ α in 𝓝[<] (1/t), IsLevel 0 (criticalG t α) (c α)) :
    Tendsto (fun α => c α ^ (1/(t+1)) / (1-t*α)) (𝓝[<] (1/t))
      (𝓝 ((2*t+1)/(2*(t+1)^2))) := by
  have hp : 0 < t+1 := by linarith
  have hq : 0 < 2*t+1 := by linarith
  have h := (tendsto_const_nhds (x := (1:ℝ))).div
    ((critical_moment_limit ht hc).const_mul (t+1)) (by positivity)
  rw [show 1/((t+1)*(2*(t+1)/(2*t+1))) = (2*t+1)/(2*(t+1)^2) by field_simp] at h
  apply h.congr'
  filter_upwards [hc,(drift_left ht).2] with α hα hp'
  exact (critical_root_ratio ht hp'.1.le hα).symm

theorem critical_drift_asymptotic (ht : 1 ≤ t)
    (hc : ∀ᶠ α in 𝓝[<] (1/t), IsLevel 0 (criticalG t α) (c α)) :
    Tendsto (fun α => c α ^ (1/(t+1)) / ((1-t*α) * ((2*t+1)/(2*(t+1)^2))))
      (𝓝[<] (1/t)) (𝓝 1) := by
  have hp : 0 < t+1 := by linarith
  have hq : 0 < 2*t+1 := by linarith
  have h := (critical_drift_first_order ht hc).div_const ((2*t+1)/(2*(t+1)^2))
  rw [div_self (by positivity : (2*t+1)/(2*(t+1)^2) ≠ 0)] at h
  exact h.congr' (Eventually.of_forall fun _ => div_div _ _ _)

/-- No choice of a level curve is an additional assumption. Each
value below the drift boundary is uniquely fixed by the integral. -/
theorem critical_levels_first_order (ht : 1 ≤ t) :
    ∃ c : ℝ → ℝ, (∀ α < 1/t, IsLevel 0 (criticalG t α) (c α) ∧
      ∀ b, IsLevel 0 (criticalG t α) b → b = c α) ∧
      Tendsto (fun α => c α ^ (1/(t+1)) / (1-t*α)) (𝓝[<] (1/t))
        (𝓝 ((2*t+1)/(2*(t+1)^2))) := by
  have hex (α : ℝ) : ∃ a : ℝ, α < 1/t → IsLevel 0 (criticalG t α) a ∧
      ∀ b, IsLevel 0 (criticalG t α) b → b = a := by
    by_cases h : α < 1/t
    · obtain ⟨a,ha,hu⟩ := critical_level_unique ht h
      exact ⟨a,fun _ => ⟨ha,hu⟩⟩
    exact ⟨0, fun h' => (h h').elim⟩
  choose c hc using hex
  refine ⟨c,hc,critical_drift_first_order ht ?_⟩
  filter_upwards [self_mem_nhdsWithin] with α hα
  exact (hc α hα).1

end StructureCompetition.CubicTransition
