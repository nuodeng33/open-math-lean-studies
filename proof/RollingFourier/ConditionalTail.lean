module
public import RollingFourier.Occupancy
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal
noncomputable section

variable {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A bounded, conditionally centered increment has a conditional
sub-Gaussian MGF. Derived from conditional expectation kernels and the
ordinary Hoeffding lemma; no MGF or tail inequality is assumed. -/
theorem conditional_bounded_subgaussian (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (X : Ω → ℝ) (B : ℝ≥0) (hX : Measurable[mΩ] X)
    (hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (-(B:ℝ)) (B:ℝ))
    (hz : μ[X | m] =ᵐ[μ] 0) :
    HasCondSubgaussianMGF m hm X (B^2) μ := by
  have hint : Integrable X μ := Integrable.of_mem_Icc _ _ hX.aemeasurable hb
  have hzt : μ[X | m] =ᵐ[μ.trim hm] 0 :=
    StronglyMeasurable.ae_eq_trim_of_stronglyMeasurable hm stronglyMeasurable_condExp
      stronglyMeasurable_zero hz
  have hker := (condExp_ae_eq_trim_integral_condExpKernel (mΩ := mΩ) hm hint).symm.trans hzt
  have hbker : ∀ᵐ ω ∂μ.trim hm, ∀ᵐ a ∂condExpKernel (mΩ := mΩ) μ m ω, X a ∈ Set.Icc (-(B:ℝ)) (B:ℝ) := by
    apply Measure.ae_ae_of_ae_comp
    rwa [condExpKernel_comp_trim (mΩ := mΩ) hm]
  unfold HasCondSubgaussianMGF
  constructor
  · intro t
    rw [condExpKernel_comp_trim (mΩ := mΩ) hm]
    exact integrable_exp_mul_of_mem_Icc hX.aemeasurable hb
  · filter_upwards [hker,hbker] with ω hω hbω t
    have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (μ := condExpKernel (mΩ := mΩ) μ m ω) hX.aemeasurable hbω hω
    have hparam : ((‖(B:ℝ) - -(B:ℝ)‖₊ / 2)^2 : ℝ≥0) = B^2 := by
      apply NNReal.eq
      simp only [NNReal.coe_pow,NNReal.coe_div,NNReal.coe_ofNat,coe_nnNorm,Real.norm_eq_abs]
      rw [abs_of_nonneg (by linarith [B.coe_nonneg])]
      ring
    rw [hparam] at h
    exact h.mgf_le t

/-- Any [0,B]-valued adapted observation can be centered at its actual
conditional mean. This is the bounded increment used by the stopped
pair-count martingale, where the conditional mean is computed from
the independent proposal at the next position. -/
theorem conditional_centered_subgaussian (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (X : Ω → ℝ) (B : ℝ≥0) (hX : Measurable[mΩ] X)
    (hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0:ℝ) (B:ℝ)) :
    HasCondSubgaussianMGF m hm (fun ω => X ω-(μ[X | m]) ω) (B^2) μ := by
  have hXi := Integrable.of_mem_Icc _ _ hX.aemeasurable hb
  have hmi := integrable_condExp (μ := μ) (m := m) (f := X)
  have hcentm : StronglyMeasurable[m] (μ[X | m]) := stronglyMeasurable_condExp
  have hcent0 : 0 ≤ᵐ[μ] μ[X | m] := condExp_nonneg (hb.mono fun _ h => h.1)
  have hcentB : μ[X | m] ≤ᵐ[μ] fun _ => (B:ℝ) := by
    have H := condExp_mono hXi (integrable_const (B:ℝ)) (hb.mono fun _ h => h.2) (m := m)
    rwa [condExp_const hm] at H
  have hbound : ∀ᵐ ω ∂μ, X ω-(μ[X | m]) ω ∈ Set.Icc (-(B:ℝ)) (B:ℝ) := by
    filter_upwards [hb,hcent0,hcentB] with ω h₁ h₂ h₃
    change (0:ℝ) ≤ (μ[X | m]) ω at h₂
    exact ⟨by linarith [h₁.1],by linarith [h₁.2]⟩
  have hzero : μ[(fun ω => X ω-(μ[X | m]) ω) | m] =ᵐ[μ] 0 := by
    have H := condExp_sub hXi hmi m
    rw [condExp_of_stronglyMeasurable hm hcentm hmi] at H
    filter_upwards [H] with ω hω
    change (μ[X - μ[X | m] | m]) ω = 0
    rw [hω]
    simp
  exact conditional_bounded_subgaussian (mΩ := mΩ) m hm _ B
    (hX.sub (hcentm.mono hm).measurable) hbound hzero

/-- Predictable weights times an actual fresh coin, centered at its
unconditional mean, have conditional mean zero and bounded size.
Independence of the fresh coin from the past is the premise supplied
by independent trial coins; the activation (before quota) and unused
charge may depend arbitrarily on the past. -/
theorem weighted_fresh_coin (m c : MeasurableSpace Ω) (hm : m ≤ mΩ) (hc : c ≤ mΩ)
    (coin w : Ω → ℝ) (α : ℝ) (B : ℝ≥0)
    (hcoin : StronglyMeasurable[c] coin) (hw : StronglyMeasurable[m] w)
    (hInd : Indep c m μ) (hα : ∫ ω, coin ω ∂μ = α)
    (hcoin01 : ∀ ω, coin ω ∈ Set.Icc (0:ℝ) 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hw01 : ∀ ω, w ω ∈ Set.Icc (0:ℝ) (B:ℝ)) :
    HasCondSubgaussianMGF m hm (fun ω => w ω * (coin ω-α)) (B^2) μ := by
  let X := fun ω => w ω * (coin ω-α)
  have hcm : Measurable[mΩ] coin := (hcoin.mono hc).measurable
  have hwm : Measurable[mΩ] w := (hw.mono hm).measurable
  have hXm : Measurable[mΩ] X := hwm.mul (hcm.sub_const _)
  have hb (ω : Ω) : X ω ∈ Set.Icc (-(B:ℝ)) (B:ℝ) := by
    dsimp [X]
    have hlo : -1 ≤ coin ω-α := by linarith [(hcoin01 ω).1]
    have hhi : coin ω-α ≤ 1 := by linarith [(hcoin01 ω).2]
    constructor
    · have H := mul_le_mul_of_nonneg_left hlo (hw01 ω).1
      linarith [(hw01 ω).2]
    · have H := mul_le_mul_of_nonneg_left hhi (hw01 ω).1
      linarith [(hw01 ω).2]
  have hci : Integrable coin μ := Integrable.of_mem_Icc _ _ hcm.aemeasurable (ae_of_all _ hcoin01)
  have hXi : Integrable X μ := Integrable.of_mem_Icc _ _ hXm.aemeasurable (ae_of_all _ hb)
  have hcent : μ[coin - fun _ => α | m] =ᵐ[μ] 0 := by
    have hcond := condExp_indep_eq hc hm hcoin hInd
    rw [hα] at hcond
    filter_upwards [condExp_sub hci (integrable_const α) m,hcond] with ω h₁ h₂
    simp only [Pi.sub_apply,condExp_const hm,Pi.zero_apply] at h₁ ⊢
    rw [h₁,h₂,sub_self]
  have hz : μ[X | m] =ᵐ[μ] 0 := by
    have H := condExp_mul_of_stronglyMeasurable_left hw hXi (hci.sub (integrable_const α))
    filter_upwards [H,hcent] with ω h₁ h₂
    change (μ[X | m]) ω = 0
    change (μ[X | m]) ω = w ω * (μ[coin - fun _ => α | m]) ω at h₁
    rw [h₁,h₂]
    simp
  exact conditional_bounded_subgaussian (mΩ := mΩ) m hm X B hXm (ae_of_all _ hb) hz

/-- Actual independent trial coins at each gate: predictable weight
includes both the unused amount and the before-quota indicator. The
weights can depend on the entire past. Azuma follows from the MGF
derived above, not a tail assumption. -/
theorem weighted_trial_tail (ℱ : Filtration ℕ mΩ)
    (coin w : ℕ → Ω → ℝ) (α : ℝ) (B : ℝ≥0)
    (hc : ℕ → MeasurableSpace Ω)
    (hcle : ∀ i, hc i ≤ ℱ (i+1))
    (hcoin : ∀ i, StronglyMeasurable[hc i] (coin i))
    (hw : ∀ i, StronglyMeasurable[ℱ i] (w i))
    (hInd : ∀ i, Indep (hc i) (ℱ i) μ)
    (hα : ∀ i, ∫ ω, coin i ω ∂μ = α)
    (hcoin01 : ∀ i ω, coin i ω ∈ Set.Icc (0:ℝ) 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hw01 : ∀ i ω, w i ω ∈ Set.Icc (0:ℝ) (B:ℝ))
    (N : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ ∑ i ∈ range N, w i ω * (coin i ω-α)} ≤
      Real.exp (-ε^2/(2*(N:ℝ)*(B:ℝ)^2)) := by
  let Y : ℕ → Ω → ℝ := fun j =>
    match j with
    | 0 => 0
    | i+1 => fun ω => w i ω*(coin i ω-α)
  let C : ℕ → ℝ≥0 := fun j => match j with | 0 => 0 | _+1 => B^2
  have hY : StronglyAdapted ℱ Y := by
    intro i
    cases i with
    | zero => exact stronglyMeasurable_zero
    | succ i =>
      exact ((hw i).mono (ℱ.mono (Nat.le_succ i))).mul
        (((hcoin i).mono (hcle i)).sub stronglyMeasurable_const)
  have hG (i : ℕ) :
      HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (Y (i+1)) (C (i+1)) μ :=
    weighted_fresh_coin (ℱ i) (hc i) (ℱ.le i) ((hcle i).trans (ℱ.le (i+1)))
      (coin i) (w i) α B (hcoin i) (hw i) (hInd i) (hα i) (hcoin01 i)
      hα0 hα1 (hw01 i)
  have H := measure_sum_ge_le_of_hasCondSubgaussianMGF hY
    (show HasSubgaussianMGF (Y 0) (C 0) μ from HasSubgaussianMGF.zero)
    (N+1) (fun i _ => hG i) hε
  have hYsum (ω : Ω) : (∑ i ∈ range (N+1), Y i ω) = ∑ i ∈ range N, w i ω*(coin i ω-α) := by
    rw [Finset.sum_range_succ']
    simp [Y]
  simp_rw [hYsum] at H
  have hsum : (∑ i ∈ range (N+1), C i) = N • B^2 := by
    rw [Finset.sum_range_succ']
    simp [C]
  rw [hsum,nsmul_eq_mul,NNReal.coe_mul,NNReal.coe_natCast,NNReal.coe_pow] at H
  simpa [mul_assoc] using H

end
end MultiplicationBudget.RollingFourier
