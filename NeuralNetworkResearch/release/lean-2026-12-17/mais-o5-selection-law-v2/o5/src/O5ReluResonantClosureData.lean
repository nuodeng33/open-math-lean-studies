import Batteries.Tactic.OpenPrivate
import O5ReluResonantEnergyLimit
import O5WeightedAngularLimit

/-! Bundle the very same correction coefficient, its derivative, and the
positive gap to its own limit. Also verify the original angular path
regularity used in physical-time integration. -/
open Filter MeasureTheory Set InnerProductSpace
open scoped Topology Interval NNReal
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionFaceOperator MAIS.SelectionEnergy
open MAIS.SelectionNormalizedFlow MAIS.SelectionExponentialEnvelope MAIS.O5ExponentialAngular
open private MAIS.O5ExponentialAngular.parameterUnpack_norm from O5ReluPhysicalPackedFlow
open private MAIS.O5ExponentialAngular.antitone_tail_limit from O5ExponentialRayleighLimit
open private MAIS.O5ExponentialAngular.locallyLipschitzOn_combine_scalar from O5ReluResonantEnergyLimit

namespace MAIS.O5ResonantData
noncomputable section
variable {I G : Type} [Group G] [Fintype G] [Fintype I]

theorem physical_compact_lipschitz_quotient_angle (rate T B l : ℝ) (p v : ℝ → Params I G)
    (hp : ContinuousOn p (Ici T)) (hpos : ∀ t ≥ T, 0 < normSq (p t))
    (hvel : ∀ᵐ t : ℝ, T < t → HasDerivAt p (v t) t)
    (hcl : ∀ᵐ t : ℝ, T < t → -euclideanCovector (v t) ∈ clarke rate (p t))
    (hFTC : ∀ a b : ℝ, T ≤ a → a ≤ b → (∫ t in a..b, v t) = p b-p a)
    (a b : ℝ) (ha : T ≤ a) (hab : a ≤ b) :
    ∃ L M : ℝ≥0, LipschitzOnWith L
      (fun t => energyGap rate (p t)/normSq (p t)+B*normSq (p t)-l) (Icc a b) ∧
      LipschitzOnWith M (fun t => unit (parameterUnpack (p t))) (Icc a b) := by
  let d t := energyGap rate (p t)
  let s t := normSq (p t)
  let u := parameterUnpack ∘ p
  obtain ⟨K,hK⟩ := trajectory_lipschitz_of_integral_velocity rate T p v hp hvel hcl ha hab
    (fun x y hx _ hxy => hFTC x y (ha.trans hx.1) hxy)
  obtain ⟨M,hM⟩ := lipschitzOnWith_energyGap_of_trajectory rate p hab hK
    (fun x hx => hpos x (ha.trans hx.1))
  obtain ⟨N,hN⟩ := squaredRadius_compact_lip rate T p v hp hvel hcl hFTC a b ha hab
  obtain ⟨J,hJ⟩ := isCompact_Icc.exists_bound_of_continuousOn hM.continuousOn
  obtain ⟨t₀,ht₀,hmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨a,left_mem_Icc.mpr hab⟩ hN.continuousOn
  let m : ℝ≥0 := ⟨s t₀,normSq_nonneg _⟩
  let C₀ : ℝ≥0 := ⟨max J 0,le_max_right _ _⟩
  have hRatio : LipschitzOnWith (M/m+C₀*N/m^2) (fun t => d t/s t) (Icc a b) := by
    refine lipschitz_quotient hM hN ?_ (hpos t₀ (ha.trans ht₀.1)) (fun t ht => hmin ht)
    intro x hx
    exact (by simpa only [Real.norm_eq_abs] using hJ x hx : _ ≤ J).trans (le_max_left _ _)
  have hBN : LipschitzOnWith (‖B‖₊*N) (fun t => B*s t) (Icc a b) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simp only [Real.dist_eq,← mul_sub,abs_mul,NNReal.coe_mul,coe_nnnorm,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (by
      simpa only [Real.dist_eq] using hN.dist_le_mul x hx y hy) (abs_nonneg B)).trans_eq (by ring)
  have hU := parameterUnpack.lipschitz.comp_lipschitzOnWith hK
  obtain ⟨P,_,hP,_⟩ := lipschitz_unit_and_log_on_compact hab hU (fun t ht =>
    norm_ne_zero_iff.mp (by rw [Function.comp_apply,MAIS.O5ExponentialAngular.parameterUnpack_norm]; exact
      (radius_pos (hpos t (ha.trans ht.1))).ne'))
  refine ⟨M/m+C₀*N/m^2+‖B‖₊*N,P,?_ ,hP⟩
  refine LipschitzOnWith.of_dist_le_mul (fun x hx y hy => ?_)
  simpa only [Real.dist_eq,sub_sub_sub_cancel_right] using (hRatio.add hBN).dist_le_mul x hx y hy

theorem resonant_physical_gap_data (rate T : ℝ) (p v : ℝ → Params I G)
    (hRate : 0 < rate) (hp : ContinuousOn p (Ici T))
    (hpos : ∀ t ≥ T, 0 < normSq (p t))
    (hzero : Tendsto p atTop (𝓝 0))
    (hq : Tendsto (fun t => normalizedCorrelation (p t)) atTop (𝓝 rate))
    (hvel : ∀ᵐ t : ℝ, T < t → HasDerivAt p (v t) t)
    (hcl : ∀ᵐ t : ℝ, T < t → -euclideanCovector (v t) ∈ clarke rate (p t))
    (hFTC : ∀ a b : ℝ, T ≤ a → a ≤ b → (∫ t in a..b, v t) = p b-p a) :
    ∃ R ≥ T, ∃ B > 0, ∃ (l : ℝ) (w : ℝ → ℝ),
      let s t := normSq (p t)
      let D t := Real.sqrt (normSq (physicalAngularVelocity (p t) (v t))) / s t
      let H t := energyGap rate (p t)/s t+B*s t-l
      Tendsto H atTop (𝓝 0) ∧ (∀ t ≥ R, 0 < H t) ∧
        ∀ᵐ t : ℝ, R < t → HasDerivAt H (w t) t ∧ w t ≤ -(s t*((D t)^2+s t))/2 := by
  let s t := normSq (p t)
  let δ t := energyGap rate (p t)
  let j t := scaleDerivative rate (p t)
  let D t := Real.sqrt (normSq (physicalAngularVelocity (p t) (v t))) / s t
  let A t := 4*(δ t/s t+j t)
  obtain ⟨R,hR,B,hB,_,_,hDer⟩ :=
    resonant_corrected_quotient_dissipation rate T p v hRate hp hpos hzero hq hvel hcl hFTC
  let E t := δ t/s t+B*s t
  let w t := s t*(-(D t)^2-A t*(j t-δ t/s t)-B*s t*A t)
  have hEL : LocallyLipschitzOn (Ici T) E :=
    MAIS.O5ExponentialAngular.locallyLipschitzOn_combine_scalar B
      (resonantQuotient_local_lip rate T p v hp hpos hvel hcl hFTC)
      (locallyLipschitzOn_normSq_of_integral_velocity rate T p v hp hvel hcl hFTC)
  have hEL' : LocallyLipschitzOn (Ici R) E := hEL.mono (fun _ ht => hR.trans ht)
  have hTrue : ∀ᵐ t : ℝ, R < t → HasDerivAt E (w t) t ∧ w t ≤ -(s t*((D t)^2+s t))/2 :=
    hDer.mono fun _ ht hr => (ht hr).2
  have hStrict : ∀ᵐ t : ℝ, R < t → HasDerivAt E (w t) t ∧ w t < 0 := by
    filter_upwards [hTrue] with t ht hr
    exact ⟨(ht hr).1,(ht hr).2.trans_lt (div_neg_of_neg_of_pos
      (neg_lt_zero.mpr (mul_pos (hpos t (hR.trans hr.le))
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (hpos t (hR.trans hr.le))))) (by norm_num))⟩
  have hMono := antitoneOn_of_ae_hasDerivAt_nonpos hEL' (hStrict.mono fun _ ht hr => ⟨(ht hr).1,(ht hr).2.le⟩)
  have hδ := (energyGap_antitone_of_zero_limit rate T p v hp hzero hpos hvel hcl hFTC).1
  have hEn (t : ℝ) (ht : R ≤ t) : 0 ≤ E t :=
    add_nonneg (div_nonneg (hδ t (hR.trans ht)) (hpos t (hR.trans ht)).le)
      (mul_nonneg hB.le (hpos t (hR.trans ht)).le)
  obtain ⟨l,hl⟩ := MAIS.O5ExponentialAngular.antitone_tail_limit E R hMono ⟨0,hEn⟩
  let H := fun t => E t-l
  have hHn (t : ℝ) (ht : R ≤ t) : 0 ≤ H t :=
    sub_nonneg.mpr (le_of_tendsto hl ((eventually_ge_atTop t).mono (fun u hu => hMono ht (ht.trans hu) hu)))
  have hHL : LocallyLipschitzOn (Ici R) H := by
    intro t ht
    obtain ⟨L,V,hV,hLip⟩ := hEL' ht
    refine ⟨L,V,hV,LipschitzOnWith.of_dist_le_mul ?_⟩
    intro x hx y hy
    simpa only [H,Real.dist_eq,sub_sub_sub_cancel_right] using hLip.dist_le_mul x hx y hy
  have hHs : ∀ᵐ t : ℝ, R < t → HasDerivAt H (w t) t ∧ w t < 0 :=
    hStrict.mono (fun _ ht hr => ⟨(ht hr).1.sub_const l,(ht hr).2⟩)
  refine ⟨R,hR,B,hB,l,w,?_ ,positive_gap_on_tail_of_strict_descent hHL hHn hHs,?_⟩
  · simpa only [H,sub_self] using hl.sub_const l
  · exact hTrue.mono (fun _ ht hr => ⟨(ht hr).1.sub_const l,(ht hr).2⟩)

#print axioms resonant_physical_gap_data
end
end MAIS.O5ResonantData
