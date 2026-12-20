module
public import RatioIntegral
@[expose] public section

/-! For an arbitrary measurable hidden cone, the signed readout ratio has
the same distribution. Computed by two dilations, without a change of the
Gaussian variance or a spherical-coordinate convention. -/
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal
noncomputable section
namespace MAIS.CoinLine.Mixed.Geometry

variable {v : ℝ≥0} {F : Set Hidden} {I : Set ℝ}

def cone (F : Set Hidden) := ∀ (c : ℝ), 0 < c → ∀ u : Hidden, c • u ∈ F ↔ u ∈ F

def ratios (F : Set Hidden) (I : Set ℝ) : Set Row :=
  {q | q.2 ∈ F ∧ q.1 / norm₂ q.2 ∈ I}

theorem ratios_m (hm : MeasurableSet F) (hi : MeasurableSet I) :
    MeasurableSet (ratios F I) :=
  (hm.preimage measurable_snd).inter (hi.preimage (by unfold norm₂; fun_prop))

theorem norm2_sq (u : Hidden) : norm₂ u ^ 2 = u.1^2 + u.2.1^2 + u.2.2^2 :=
  Real.sq_sqrt (by positivity)

theorem norm2_pos {u : Hidden} (h : u ≠ 0) : 0 < norm₂ u := by
  apply Real.sqrt_pos.mpr
  by_contra! hp
  have h0 : u.1 = 0 := by nlinarith [sq_nonneg u.2.1,sq_nonneg u.2.2]
  have h1 : u.2.1 = 0 := by nlinarith [sq_nonneg u.1,sq_nonneg u.2.2]
  have h2 : u.2.2 = 0 := by nlinarith [sq_nonneg u.1,sq_nonneg u.2.1]
  exact h (Prod.ext h0 (Prod.ext h1 h2))

theorem norm2_smul {c : ℝ} (hc : 0 ≤ c) (u : Hidden) :
    norm₂ (c • u) = c * norm₂ u := by
  unfold norm₂
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_pow,← mul_add]
  rw [Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc]

theorem p4_radial (v : ℝ≥0) (u : Hidden) (z c : ℝ) (h : c^2 = 1+z^2) :
    p4 v (norm₂ u * z,u) = p4 v (0,c • u) := by
  let a := (√(2 * π * v))⁻¹
  have aux (x y w t : ℝ) : p4 v (x,y,w,t) =
      a^4 * exp ((-(x^2) - y^2 - w^2 - t^2)/(2*v)) := by
    simp only [p4,p3,gaussianPDFReal,sub_zero,sub_div,a]
    simp only [sub_eq_add_neg,←neg_div,exp_add]
    ring
  change p4 v (_,u.1,u.2.1,u.2.2) =
    p4 v (0,c * u.1,c * u.2.1,c * u.2.2)
  rw [aux,aux,mul_pow,norm2_sq,mul_pow,mul_pow,mul_pow,h]
  congr 3
  <;> ring

def center (v : ℝ≥0) (F : Set Hidden) (u : Hidden) :=
  F.indicator (fun b => norm₂ b * p4 v (0,b)) u

theorem hiddenHaar : Measure.IsAddHaarMeasure (volume : Measure Hidden) :=
  by change ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))).IsAddHaarMeasure; infer_instance
attribute [local instance] hiddenHaar

theorem ae_not_zero : ∀ᵐ u : Hidden, u ≠ 0 := by
  rw [ae_iff]
  simpa using measure_singleton (μ := (volume : Measure Hidden)) (0:Hidden)

theorem inner_ratio (v : ℝ≥0) (hF : cone F) (I : Set ℝ) (z : ℝ) :
    (∫ u, norm₂ u * (ratios F I).indicator (p4 v) (norm₂ u * z,u)) =
      I.indicator radial z * ∫ u, center v F u := by
  by_cases hz : z ∈ I
  · let c := √(1+z^2)
    have hc : 0 < c := by unfold c; positivity
    have h : c^2 = 1+z^2 := Real.sq_sqrt (by positivity)
    rw [indicator_of_mem hz]
    calc
      _ = ∫ u : Hidden, c⁻¹ * center v F (c • u) := by
        apply integral_congr_ae
        filter_upwards [ae_not_zero] with u hu
        have hn := norm2_pos hu
        by_cases hf : u ∈ F
        · have hr : (norm₂ u * z,u) ∈ ratios F I :=
            ⟨hf,by change (norm₂ u * z) / norm₂ u ∈ I; rwa [mul_div_cancel_left₀ _ hn.ne']⟩
          unfold center
          rw [indicator_of_mem hr, indicator_of_mem ((hF c hc u).mpr hf),
            norm2_smul hc.le,p4_radial v u z c h]
          field_simp
        · have hr : (norm₂ u * z,u) ∉ ratios F I := fun a => hf a.1
          unfold center
          rw [indicator_of_notMem hr,indicator_of_notMem (mt (hF c hc u).mp hf),mul_zero,mul_zero]
      _ = _ := by
        rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume (center v F) c (hR := hc.le),
          smul_eq_mul,←mul_assoc,←mul_inv,Module.finrank_prod,Module.finrank_prod,
          Module.finrank_self,show 1+(1+1)=(3:ℕ) by decide,←pow_succ',radial,←h,←pow_mul]
  · rw [indicator_of_notMem hz, zero_mul]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_not_zero] with u hu
    have hn := norm2_pos hu
    have hr : (norm₂ u * z,u) ∉ ratios F I := by
      intro h
      have h' : (norm₂ u * z) / norm₂ u ∈ I := h.2
      rw [mul_div_cancel_left₀ _ hn.ne'] at h'
      exact hz h'
    rw [indicator_of_notMem hr, mul_zero]
    rfl

theorem ratio_law (hv : v ≠ 0) (hm : MeasurableSet F) (hF : cone F) (hi : MeasurableSet I) :
    (rowLaw v).real (ratios F I) =
      (hiddenLaw v).real F * (2/π * ∫ z in I, radial z) := by
  have h (J : Set ℝ) (hj : MeasurableSet J) :
      (rowLaw v).real (ratios F J) = (∫ z in J, radial z) * ∫ u, center v F u := by
    have hM := ratios_m hm hj
    rw [mass4 hv hM]
    change (∫ q, (ratios F J).indicator (p4 v) q ∂(volume : Measure ℝ).prod volume) = _
    rw [rescale (μ := volume) (ν := volume)
      ((p4_integrable v).indicator hM) ((p4_m v).indicator hM)
        (show Measurable norm₂ by unfold norm₂; fun_prop)
        ((ae_not_zero).mono (fun _ hu => norm2_pos hu))]
    simp only [Module.finrank_self,pow_one,smul_eq_mul,inner_ratio v hF J]
    rw [integral_mul_const,integral_indicator hj]
  have h0 := h univ MeasurableSet.univ
  rw [show ratios F univ = (univ : Set ℝ) ×ˢ F by ext q; simp [ratios],
    measureReal_prod_prod,probReal_univ,one_mul,setIntegral_univ,radial_total] at h0
  rw [h I hi,h0]
  field_simp

#print axioms ratio_law
end MAIS.CoinLine.Mixed.Geometry
