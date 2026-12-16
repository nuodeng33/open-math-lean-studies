import MAISDecayRayAction
import MAISDecayThreshold

/-! The matching trajectory and the combined endpoint for Theorem 2. -/
namespace MAIS.Decay
noncomputable section
open Filter Topology Set MeasureTheory

private theorem integral_of_derivative {f g : ℝ → ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → HasDerivAt f (g t) t)
    (hc : ContinuousOn g (Ici 0)) : IntegralCurve f g := by
  refine ⟨fun t ht => (h t ht).continuousAt.continuousWithinAt, ?_, ?_⟩
  · intro b _
    exact (hc.mono Icc_subset_Ici_self).integrableOn_Icc
  · intro a b ha hab
    have hsub : uIcc a b ⊆ Ici 0 := by
      rw [uIcc_of_le hab]
      exact fun _ ht => ha.trans ht.1
    rw [← intervalIntegral.integral_of_le hab]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => h t (hsub ht))
      (hc.mono hsub).intervalIntegrable).symm

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
variable {χ : G → ℝ}

open private MAIS.Decay.sign_sqnorm from MAISDecay

theorem IsSign.sizeSq_point (s : IsSign χ) (i : ι) (h : ℝ) :
    sizeSq (signPoint i χ h) = 4 * Fintype.card G * h ^ 2 := by
  unfold sizeSq networkSqNorm
  rw [Finset.sum_eq_single i]
  · simp only [signPoint, ↓reduceIte, parameterSqNorm, MAIS.Decay.sign_sqnorm χ s.sign]
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  · intro j _ hj; simp [signPoint,hj,parameterSqNorm,sqNorm]
  · simp

theorem IsSign.flow (s : IsSign χ) (i : ι) {h : ℝ → ℝ} (hp : ∀ t, 0 ≤ t → 0 < h t)
    (hd : ∀ t, 0 ≤ t → HasDerivAt h (rayVelocity (Fintype.card G) (h t)) t) :
    IsClarkeFlow (universalBound G) (fun t => signPoint i χ (h t))
      (fun t => signPoint i χ (rayVelocity (Fintype.card G) (h t))) := by
  let v := fun t => rayVelocity (Fintype.card G) (h t)
  have hc : ContinuousOn h (Ici 0) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hv : ContinuousOn v (Ici 0) := (rayVelocity_continuous _).comp_continuousOn hc
  have hx (c : ℝ) : IntegralCurve (fun t => h t*c) (fun t => v t*c) :=
    integral_of_derivative (fun t ht => (hd t ht).mul_const c) (hv.mul continuousOn_const)
  have hz : IntegralCurve (fun _ => 0) (fun _ => 0) :=
    integral_of_derivative (fun t _ => hasDerivAt_const t 0) continuousOn_const
  have hi (j : ι) (a : G) : IntegralCurve (fun t => if j=i then h t*χ a else 0)
      (fun t => if j=i then v t*χ a else 0) := by
    by_cases hj : j=i
    · simpa only [hj, ↓reduceIte] using hx (χ a)
    · simpa only [hj, ↓reduceIte] using hz
  refine ⟨hi, hi, ?_, ?_⟩
  · intro j a
    by_cases hj : j=i
    · simpa only [signPoint, hj, ↓reduceIte, v, mul_assoc, mul_comm, mul_left_comm]
        using hx (Real.sqrt 2 * χ a)
    · simpa only [signPoint, hj, ↓reduceIte] using hz
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    exact s.ray_inclusion i (hp t ht)

/-- Theorem 2: all trajectories obey the upper rate. If a nontrivial sign
character exists, at every positive width one attains the stated equivalent,
including the exact constant, not merely a matching big-Theta exponent. -/
theorem group_decay_critical_rate (G ι : Type*) [Group G] [Fintype G] [Nontrivial G]
    [Fintype ι] [Nonempty ι] :
    (∀ x v : ℝ → Weights ι G, IsClarkeFlow (decayThreshold G) x v →
      ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → Real.sqrt (sizeSq (x t)) ≤ C / Real.sqrt (1+t)) ∧
    (HasSignCharacter G → ∃ x v : ℝ → Weights ι G,
      IsClarkeFlow (decayThreshold G) x v ∧
      Tendsto (fun t => Real.sqrt (sizeSq (x t)) /
        (Fintype.card G * Real.sqrt (2/t))) atTop (𝓝 1)) := by
  classical
  refine ⟨fun _ _ h => h.critical_rate, ?_⟩
  intro hχ
  rw [decayThreshold_eq_universal_iff_sign.mpr hχ]
  obtain ⟨χ, hv, hm, hn⟩ := hχ
  have s : IsSign χ := ⟨hv, hm, hn⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  let g : ℝ := Fintype.card G
  have hg : 0 < g := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨h, hp, hd, ht⟩ := critical_scalar_solution g hg
  refine ⟨_, _, s.flow i hp hd, ?_⟩
  have hl : Tendsto (fun t => Real.sqrt ((t * h t ^ 2) * (2 / g))) atTop (𝓝 1) := by
    have he : (g/2)*(2/g) = 1 := by field_simp
    simpa only [he, Real.sqrt_one] using (ht.mul_const (2/g)).sqrt
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t he
  rw [s.sizeSq_point]
  change Real.sqrt _ = Real.sqrt (4 * g * h t ^ 2) / (g * Real.sqrt (2/t))
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity), div_pow, mul_pow g,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp
  ring

#print axioms group_decay_critical_rate
end
end MAIS.Decay
