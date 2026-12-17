module

public import O5ExponentialRayleighChain
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-! Completion of a single exponential mode from convergent direction and
absolutely integrable logarithmic radial error. No limiting radius, no
nonzero mode coefficient, and no angular convergence rate is prescribed. -/
open Filter MeasureTheory Set InnerProductSpace
open scoped Topology Interval NNReal
namespace MAIS.O5ExponentialAngular
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem true_mode_of_integrable_log_radius {u : ℝ → E} {x : E} {T dStar : ℝ}
    {err : ℝ → ℝ} (hnz : ∀ t ≥ T, u t ≠ 0)
    (hangle : Tendsto (fun t => unit (u t)) atTop (𝓝 x))
    (hI : IntegrableOn err (Ioi T) volume)
    (hFTC : ∀ t ≥ T, (∫ s in T..t, err s) =
      ((Real.log ‖u t‖ - dStar*t) - (Real.log ‖u T‖-dStar*T))) :
    ∃ w : E, w ≠ 0 ∧ Tendsto (fun t => Real.exp (-dStar*t) • u t) atTop (𝓝 w) := by
  let L := (∫ t in Ioi T, err t) + (Real.log ‖u T‖-dStar*T)
  have h := intervalIntegral_tendsto_integral_Ioi T hI tendsto_id
  have hlog : Tendsto (fun t => Real.log ‖u t‖ - dStar*t) atTop (𝓝 L) := by
    apply (h.add_const (Real.log ‖u T‖ - dStar*T)).congr'
    filter_upwards [eventually_ge_atTop T] with t ht
    change (∫ s in T..t, err s) + (Real.log ‖u T‖-dStar*T) = _
    rw [hFTC t ht,sub_add_cancel]
  have hnorm : ‖x‖ = 1 := by
    have h := hangle.norm
    have hid : (fun t => ‖unit (u t)‖) =ᶠ[atTop] fun _ => (1:ℝ) :=
      (eventually_ge_atTop T).mono (fun t ht => norm_unit (hnz t ht))
    exact tendsto_nhds_unique (h.congr' hid) tendsto_const_nhds
  have hx : x ≠ 0 := by
    intro hz
    rw [hz,norm_zero] at hnorm
    norm_num at hnorm
  refine ⟨Real.exp L • x, smul_ne_zero (Real.exp_pos L).ne' hx,?_⟩
  apply (hlog.rexp.smul hangle).congr'
  filter_upwards [eventually_ge_atTop T] with t ht
  change Real.exp (Real.log ‖u t‖-dStar*t) • unit (u t) = Real.exp (-dStar*t) • u t
  rw [sub_eq_add_neg,add_comm,Real.exp_add, Real.exp_log (norm_pos_iff.mpr (hnz t ht)),
    ← smul_smul,norm_smul_unit, neg_mul]

/-- A locally Lipschitz logarithmic radius with the actual radial derivative
supplies the interval identities needed by the scalar amplitude limit. -/
theorem true_mode_of_ae_radial_velocity {u : ℝ → E} {x : E} {T dStar : ℝ}
    {err : ℝ → ℝ} (hnz : ∀ t ≥ T, u t ≠ 0)
    (hangle : Tendsto (fun t => unit (u t)) atTop (𝓝 x))
    (hI : IntegrableOn err (Ioi T) volume)
    (hL : ∀ t ≥ T, ∃ K : ℝ≥0,
      LipschitzOnWith K (fun s => Real.log ‖u s‖-dStar*s) (Icc T t))
    (hD : ∀ᵐ t : ℝ, T < t → HasDerivAt (fun s => Real.log ‖u s‖) (dStar+err t) t) :
    ∃ w : E, w ≠ 0 ∧ Tendsto (fun t => Real.exp (-dStar*t) • u t) atTop (𝓝 w) := by
  apply true_mode_of_integrable_log_radius hnz hangle hI
  intro t ht
  obtain ⟨K,hK⟩ := hL t ht
  apply (MAIS.SelectionSlowTime.integral_eq_sub_of_lipschitzOn ht hK ?_).2
  filter_upwards [hD] with s hs hst
  have hlin : HasDerivAt (fun z : ℝ => dStar*z) dStar s := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id s).const_mul dStar
  convert (hs hst.1).sub hlin using 1
  ring

#print axioms true_mode_of_integrable_log_radius
#print axioms true_mode_of_ae_radial_velocity
end
end MAIS.O5ExponentialAngular
