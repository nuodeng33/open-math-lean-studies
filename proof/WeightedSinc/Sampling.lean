module

public import WeightedSinc.Window

@[expose] public section
namespace MultiplicationBudget.WeightedSinc
open Finset DiscreteFourier
noncomputable section

variable {A : Type} [Fintype A]

/-- The exact product weights of q independent samples with real weights. -/
def sampleWeight (w : A → ℝ) (q : ℕ) (g : Fin q → A) : ℝ := ∏ j, w (g j)

omit [Fintype A] in
lemma sampleWeight_nonneg (w : A → ℝ) (q : ℕ) (hw : ∀ i, 0 ≤ w i) (g : Fin q → A) :
    0 ≤ sampleWeight w q g := prod_nonneg fun _ _ => hw _

lemma sampleWeight_total (w : A → ℝ) (q : ℕ) (hw : ∑ i, w i = 1) :
    ∑ p : Fin q → A, sampleWeight w q p = 1 := by
  unfold sampleWeight
  rw [← Fintype.sum_pow,hw,one_pow]

lemma fourier_samples (w : A → ℝ) (x : A → ℤ) (q : ℕ) (t : ℝ) :
    fourier (sampleWeight w q) (samples x q) t = (fourier w x t)^q := by
  unfold fourier
  rw [Fintype.sum_pow]
  apply sum_congr rfl
  intro g hg
  simp only [sampleWeight,samples,tone_sum,Complex.ofReal_prod,prod_mul_distrib]

/-- The actual convolution of a finite real-weighted probability law is
represented without approximating or replacing its weights. -/
theorem sample_interval (w : A → ℝ) (x : A → ℤ) (q : ℕ) (c M : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hM : 0 < M) :
    intervalMass (sampleWeight w q) (samples x q) c M ≤
      16*M*(∫ t in FrequencyPacking.band M, ‖fourier w x t‖^q) := by
  have h := interval_length (sampleWeight w q) (samples x q) c M
    (sampleWeight_nonneg w q hw) hM
  simpa only [fourier_samples,norm_pow] using h

end
end MultiplicationBudget.WeightedSinc
