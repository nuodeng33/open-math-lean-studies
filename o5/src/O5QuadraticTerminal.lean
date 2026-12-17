module

public import O5QuadraticOrigin
public import O5QuadraticNonzero

@[expose] public section

/-! Return the exact inverse-time dichotomy to the actual real-time
projection detector on any physical zero-collapse trajectory. -/
open MAIS.SelectionRadial MAIS.SelectionNonzeroLimit MAIS.SelectionSupport Filter Set
open scoped Topology
namespace MAIS.O5Regular
noncomputable section
variable {G I : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]

theorem terminal_quadratic_zero_parameter {rate : ℝ} (hr : 0 < rate)
    {p : ℝ → Params I G} (hp : QuadraticPath rate p) (h0 : Tendsto p atTop (𝓝 0)) :
    ∃ B : Key G → ℝ, ∀ k, Tendsto (fun t => quadraticWeight (p t) k) atTop (𝓝 (B k)) := by
  let a := 2*rate
  let s : ℝ → ℝ := fun t => Real.exp (-a*t)
  let z := quadraticInverseParams a p
  have ha : 0 < a := by dsimp [a]; positivity
  have hs (t : ℝ) : 0 < s t := Real.exp_pos _
  have hclock (t : ℝ) : quadraticInverseTime a (s t) = t := by
    simp only [s,quadraticInverseTime,Real.log_exp,neg_mul,neg_neg]
    field_simp
  have hparams (t : ℝ) : z (s t) = (s t)⁻¹ • p t := by simp [z,quadraticInverseParams,hclock]
  have htime : Tendsto s atTop (𝓝[>] (0:ℝ)) :=
    tendsto_inf.mpr ⟨MAIS.O5SmallFlow.exp_neg_tendsto ha,
      tendsto_principal.mpr (Eventually.of_forall hs)⟩
  rcases inverse_profile_dichotomy hr hp h0 with hz | ⟨n,U,hU,hlim⟩
  · refine ⟨fun _ => 0,fun k => tendsto_const_nhds.congr' ?_⟩
    have hz' := htime.eventually hz
    filter_upwards [hz'] with t ht
    have hP : quadraticWeight (z (s t)) k = 0 := by
      unfold quadraticWeight
      rw [show quadraticCentered (z (s t))=0 from ht,weight_zero_tensor]
    rw [hparams,quadraticWeight_scale (inv_pos.mpr (hs t))] at hP
    exact hP.symm
  · let U' : LogitTable G := fun a b c => U (a,b,c)
    have hU' : U' ≠ 0 := by
      intro h
      exact hU (funext fun ⟨a,b,c⟩ => congrFun (congrFun (congrFun h a) b) c)
    let scale : ℝ → ℝ := fun t => ((s t)^n)⁻¹ * ((s t)⁻¹)^3
    have hscale (t : ℝ) : 0 < scale t :=
      mul_pos (inv_pos.mpr (pow_pos (hs t) n)) (pow_pos (inv_pos.mpr (hs t)) 3)
    have htensor : Tendsto (fun t => scale t • quadraticCentered (p t)) atTop (𝓝 U') := by
      refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => tendsto_pi_nhds.mpr fun c => ?_
      have hf := (tendsto_pi_nhds.mp (hlim.comp htime)) (a,b,c)
      refine hf.congr fun t => ?_
      change quadraticCentered (z (s t)) a b c / (s t)^n =
        (scale t • quadraticCentered (p t)) a b c
      rw [hparams,quadraticCentered_smul]
      simp only [scale,Pi.smul_apply,smul_eq_mul]
      ring
    refine ⟨fun k => spectralWeight (labelOf G) Subtype.val U' k,fun k => ?_⟩
    have h := (continuousAt_spectralWeight (labelOf G) Subtype.val k hU').tendsto.comp htensor
    refine h.congr fun t => ?_
    change spectralWeight (labelOf G) Subtype.val (scale t • quadraticCentered (p t)) k =
      quadraticWeight (p t) k
    exact positive_scale_invariant (hscale t) _ _

/-- The mathematical premise here is only parameter convergence to a
stationary point, not centered-logit convergence or nonvanishing. -/
theorem terminal_quadratic_of_critical_parameter_limit {rate : ℝ} (hr : 0 < rate)
    {p : ℝ → Params I G} (hp : QuadraticPath rate p) {p₀ : Params I G}
    (hlim : Tendsto p atTop (𝓝 p₀)) (hcrit : QuadraticCritical rate p₀) :
    ∃ B : Key G → ℝ, ∀ k, Tendsto (fun t => quadraticWeight (p t) k) atTop (𝓝 (B k)) := by
  by_cases h : p₀ = 0
  · exact terminal_quadratic_zero_parameter hr hp (h ▸ hlim)
  · exact ⟨quadraticWeight p₀,terminal_quadratic_nonzero_parameter hr h hcrit hlim⟩

end
end MAIS.O5Regular
#print axioms MAIS.O5Regular.terminal_quadratic_zero_parameter
#print axioms MAIS.O5Regular.terminal_quadratic_of_critical_parameter_limit
