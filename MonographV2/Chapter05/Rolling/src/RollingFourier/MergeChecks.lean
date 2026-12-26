module
public import RollingFourier.Warmup

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset MeasureTheory ProbabilityTheory OriginalOuter
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- Conditional mean for the actual independent merge proposal: the
old probability law is fixed before the iid Y proposals are drawn.
The convolution mean is at most the proposal atom cap, without inferring
any claim about a mixed convolution from two self-convolution bounds. -/
theorem merge_mean_cap (w : A → ℝ) (x : A → ℤ)
    (v : B → ℝ) (y : B → ℤ) (b : ℝ)
    (hw : ∀ a, 0 ≤ w a) (hm : ∑ a, w a = 1)
    (hv : ∀ a, 0 ≤ v a) (hvm : ∑ a, v a = 1)
    (hcap : ∀ z, OriginalOuter.atom w x z ≤ b) (z : ℤ) :
    (∫ a, OriginalOuter.atom v y (z-x a) ∂(lawPMF w hw hm).toMeasure) ≤ b := by
  rw [law_integral]
  calc
    _ = ∑ j, v j * OriginalOuter.atom w x (z-y j) := by
      unfold OriginalOuter.atom
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro i _
      have he : y j = z - x i ↔ x i = z-y j := by omega
      by_cases h : x i = z-y j <;> simp [he,h,mul_comm]
    _ ≤ ∑ j, v j*b := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcap _) (hv j)
    _ = b := by rw [← sum_mul,hvm,one_mul]

/-- Actual merge observable concentration from the independent product
law. Given old atom cap B and new proposal atom cap b, the empirical
average exceeds b+δ with probability at most exp(-T δ²/(2 B²)).
This is the single-prefix, single-z result needed for §4 merge. -/
theorem merge_empirical_tail (w : A → ℝ) (x : A → ℤ)
    (v : B → ℝ) (y : B → ℤ) (b D δ : ℝ)
    (hw : ∀ a, 0 ≤ w a) (hm : ∑ a, w a = 1)
    (hv : ∀ a, 0 ≤ v a) (hvm : ∑ a, v a = 1)
    (hcap : ∀ z, OriginalOuter.atom w x z ≤ b)
    (hOld : ∀ z, OriginalOuter.atom v y z ≤ D)
    (hD : 0 < D) (hδ : 0 ≤ δ) (T : ℕ) (hT : 0 < T) (z : ℤ) :
    (Measure.pi (fun _ : Fin T => (lawPMF w hw hm).toMeasure)).real
      {ω | b+δ ≤ (∑ i, OriginalOuter.atom v y (z-x (ω i)))/(T:ℝ)} ≤
      Real.exp (-(T:ℝ)*δ^2/(2*D^2)) := by
  let p := lawPMF w hw hm
  let f := fun a => OriginalOuter.atom v y (z-x a) / D
  have ht : 0 < (T:ℝ) := by exact_mod_cast hT
  have hf (a : A) : f a ∈ Set.Icc (-1:ℝ) 1 := by
    have hnon : 0 ≤ OriginalOuter.atom v y (z-x a) := by
      unfold OriginalOuter.atom
      exact sum_nonneg fun j _ => by
        split
        · exact hv j
        · exact le_rfl
    exact ⟨(by norm_num : (-1:ℝ) ≤ 0).trans (div_nonneg hnon hD.le), (div_le_one hD).2 (hOld _)⟩
  have hmean : (∫ a, f a ∂p.toMeasure) ≤ b/D := by
    dsimp [f,p]
    rw [integral_div]
    exact div_le_div_of_nonneg_right (merge_mean_cap w x v y b hw hm hv hvm hcap z) hD.le
  have H := iid_centered_tail p f T hf ((T:ℝ)*δ/D) (by positivity)
  have hsub : {ω : Fin T → A | b+δ ≤ (∑ i, OriginalOuter.atom v y (z-x (ω i)))/(T:ℝ)} ⊆
      {ω | (T:ℝ)*δ/D ≤ ∑ i, (f (ω i) - ∫ a, f a ∂p.toMeasure)} := by
    intro ω hω
    change b+δ ≤ _ at hω
    change (T:ℝ)*δ/D ≤ _
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    simp only [f,← sum_div]
    have hS : (b+δ)*(T:ℝ) ≤ ∑ i, OriginalOuter.atom v y (z-x (ω i)) :=
      (le_div_iff₀ ht).1 hω
    have h₁ := (div_le_div_of_nonneg_right hS hD.le)
    have h₂ := mul_le_mul_of_nonneg_left hmean ht.le
    have he : (b+δ)*(T:ℝ)/D = (T:ℝ)*δ/D + (T:ℝ)*(b/D) := by ring
    linarith only [h₁,h₂,he]
  refine (measureReal_mono hsub).trans (H.trans_eq ?_)
  congr 1
  field_simp

end
end MultiplicationBudget.RollingFourier
