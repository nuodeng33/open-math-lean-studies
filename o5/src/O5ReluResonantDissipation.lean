module

public import O5ReluResonantClock
public import O5ResonantScaleJet
public import MAISSelectionSlowDissipation

@[expose] public section

/-! Physical Eq. (7)-(8) for the actual resonant tail. Work in the
original time variable, retaining the positive slow-clock derivative
as an explicit factor in the corrected dissipation. -/
open Filter MeasureTheory Set InnerProductSpace
open scoped Topology Interval NNReal
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionFaceOperator MAIS.SelectionEnergy
open MAIS.SelectionNormalizedFlow MAIS.SelectionSlowDissipation MAIS.SelectionScaleGap
open MAIS.O5ResonantTaylor

namespace MAIS.O5ExponentialAngular
noncomputable section
variable {I G : Type} [Group G] [Fintype G] [Fintype I]

theorem resonant_corrected_quotient_dissipation (rate T : ℝ) (p v : ℝ → Params I G)
    (hRate : 0 < rate) (hp : ContinuousOn p (Ici T))
    (hpos : ∀ t ≥ T, 0 < normSq (p t))
    (hzero : Tendsto p atTop (𝓝 0))
    (hq : Tendsto (fun t => normalizedCorrelation (p t)) atTop (𝓝 rate))
    (hvel : ∀ᵐ t : ℝ, T < t → HasDerivAt p (v t) t)
    (hcl : ∀ᵐ t : ℝ, T < t → -euclideanCovector (v t) ∈ clarke rate (p t))
    (hFTC : ∀ a b : ℝ, T ≤ a → a ≤ b → (∫ t in a..b, v t) = p b-p a) :
    let s t := normSq (p t)
    let δ t := energyGap rate (p t)
    let j t := scaleDerivative rate (p t)
    let D t := Real.sqrt (normSq (physicalAngularVelocity (p t) (v t))) / s t
    let A t := 4*(δ t/s t+j t)
    ∃ R ≥ T, ∃ B > 0, ∃ K > 0,
      ∀ᵐ t : ℝ, R < t →
        |j t-δ t/s t| ≤ K*s t*(1+(D t)^2) ∧
        HasDerivAt (fun u => δ u/s u+B*s u)
          (s t*(-(D t)^2-A t*(j t-δ t/s t)-B*s t*A t)) t ∧
        s t*(-(D t)^2-A t*(j t-δ t/s t)-B*s t*A t) ≤
          -(s t*((D t)^2+s t))/2 := by
  dsimp only
  let s t := normSq (p t)
  let δ t := energyGap rate (p t)
  let j t := scaleDerivative rate (p t)
  let D t := Real.sqrt (normSq (physicalAngularVelocity (p t) (v t))) / s t
  let A t := 4*(δ t/s t+j t)
  obtain ⟨M,hM,P,hP,Q,hQ,hCoe,hτ,hMono,hClock⟩ :=
    resonant_physical_clock rate T p v hRate hp hpos hzero hq hvel hcl hFTC
  obtain ⟨N,hN,L,hL,hRay⟩ := ae_resonant_physical_rayleigh_bound rate T p v hpos hzero hq hvel hcl
  obtain ⟨C,hC,hJet⟩ := uniform_scale_jet (I := I) (G := G) rate
  let K := L+C
  have hK : 0 < K := by dsimp [K]; linarith
  let B := (Q*K+1)/P
  have hB : 0 < B := by dsimp [B]; positivity
  have hCorrection : Q*K+1/2 ≤ B*P := by
    dsimp only [B]
    rw [div_mul_cancel₀ _ hP.ne']
    linarith
  have hS : Tendsto s atTop (𝓝 0) := by
    have h : Continuous (normSq : Params I G → ℝ) := by
      unfold normSq networkSqNorm parameterSqNorm sqNorm
      fun_prop
    simpa [s,normSq,networkSqNorm,parameterSqNorm,sqNorm,Function.comp_def] using (h.tendsto 0).comp hzero
  obtain ⟨a,ha⟩ := eventually_atTop.mp ((hS.eventually_lt_const zero_lt_one).and
    (hS.eventually_lt_const (show 0< 1/(2*(Q*K)) by positivity)))
  let R := max (max M N) a
  have hRM : M ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hRN : N ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨R,hM.trans hRM,B,hB,K,hK,?_⟩
  filter_upwards [hRay,ae_resonant_physical_radial_equations rate T p v hp hpos hvel hcl]
    with t hRayt hDer ht
  have htT := hM.trans_lt (hRM.trans_lt ht)
  have hs : 0 < s t := hpos t htT.le
  obtain ⟨hs1,hsSmall⟩ := ha t ((le_max_right _ _).trans ht.le : a ≤ t)
  have hSmall : Q*K*s t ≤ 1/2 := by
    have hh := (lt_div_iff₀ (show 0<2*(Q*K) by positivity)).mp hsSmall
    linarith only [show 2*(Q*K*s t) < 1 by convert hh using 1 <;> ring]
  let x := direction (p t)
  let q := normalizedCorrelation (p t)
  have hD : (s t*D t)^2 = normSq (physicalAngularVelocity (p t) (v t)) := by
    dsimp only [D]; rw [mul_div_cancel₀ _ hs.ne',Real.sq_sqrt (normSq_nonneg _)]
  have hj := (hJet x (s t) (direction_norm_le_one hs) hs hs1.le).2.2
  have hSlope : logitSlope rate x 0 = rate-q := by
    have hh := (hasDerivAt_logitScale rate x 0).unique
      (hasDerivAt_logitScaleObjective rate x.1 x.2.1 x.2.2)
    change logitSlope rate x 0 = rate*normSq x-q at hh
    rw [show normSq x = 1 from normSq_direction hs, mul_one] at hh
    exact hh
  rw [lossQuotient_direction rate (p t) hs,hSlope] at hj
  change |(δ t-(rate-q))/s t-j t| ≤ C*s t at hj
  have hAq : |q-rate| ≤ L*((s t*D t)^2+(s t)^2) := by
    rw [hD]; exact hRayt (hRN.trans_lt ht)
  have hRateTerm : |(rate-q)/s t| ≤ L*s t*(1+(D t)^2) := by
    rw [abs_div,abs_of_pos hs,abs_sub_comm rate q]
    apply (div_le_iff₀ hs).mpr
    convert hAq using 1 <;> ring
  have hErr : |j t-δ t/s t| ≤ K*s t*(1+(D t)^2) := by
    have hEq : j t-δ t/s t = -((δ t-(rate-q))/s t-j t)-(rate-q)/s t := by
      rw [sub_div]; ring
    rw [hEq]
    calc
      _ ≤ |-((δ t-(rate-q))/s t-j t)| + |(rate-q)/s t| := by
        simpa only [sub_zero,zero_sub,abs_neg] using
          abs_sub_le (-((δ t-(rate-q))/s t-j t)) 0 ((rate-q)/s t)
      _ ≤ C*s t+L*s t*(1+(D t)^2) := by rw [abs_neg]; exact add_le_add hj hRateTerm
      _ ≤ _ := by dsimp only [K]; nlinarith only [mul_nonneg (mul_nonneg hC hs.le) (sq_nonneg (D t))]
  obtain ⟨hSD,hδD⟩ := hDer htT
  have hEqS : -(s t)^2*A t = -4*s t*(δ t+s t*j t) := by
    dsimp only [A]; field_simp [hs.ne'] <;> ring
  have hSd : HasDerivAt s (-(s t)^2*A t) t := by rwa [hEqS]
  have hδd : HasDerivAt δ (-(s t*D t)^2+j t*(-(s t)^2*A t)) t := by
    rw [show -(s t*D t)^2 = -((s t*D t)^2) by ring,hD,hEqS]
    exact hδD
  have hCof : P ≤ A t ∧ A t ≤ Q := hCoe t (hRM.trans ht.le)
  refine ⟨hErr,hasDerivAt_correctedQuotient δ s t (j t) (A t) (D t) B hs hSd hδd,?_⟩
  have hd := slowDerivative_le (s t) (δ t/s t) (j t) (A t) (D t) B P Q K
    hs.le hP.le hCof.1 hCof.2 hK.le hB.le hSmall hCorrection hErr
  linarith only [mul_le_mul_of_nonneg_left hd hs.le]

#print axioms resonant_corrected_quotient_dissipation
end
end MAIS.O5ExponentialAngular
