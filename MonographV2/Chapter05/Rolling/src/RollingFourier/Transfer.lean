module
public import RollingFourier.GoodFrequency

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Set MeasureTheory Finset OriginalOuter WeightedSinc DiscreteFourier
noncomputable section
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

lemma probability_fourier_bound (w : A → ℝ) (x : A → ℤ) (t : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i = 1) : ‖WeightedSinc.fourier w x t‖ ≤ 1 := by
  unfold WeightedSinc.fourier
  calc
    _ ≤ ∑ i, ‖(w i:ℂ)*tone (x i) t‖ := norm_sum_le _ _
    _ = 1 := by simp [tone_unit,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw _),hm]

/-- Actual weighted convolution inversion upper bound, for every integer atom. -/
theorem weighted_convolution_bound (w : A → ℝ) (x : A → ℤ) (h : ℕ) (a : ℤ) :
    OriginalOuter.atom (sampleWeight w h) (samples x h) a ≤
      ∫ t in Icc (0:ℝ) 1, ‖WeightedSinc.fourier w x t‖ ^ h := by
  have le := norm_integral_le_integral_norm (μ := volume.restrict (Icc (0:ℝ) 1))
    (fun t => WeightedSinc.fourier (sampleWeight w h) (samples x h) t*tone (-a) t)
  rw [weighted_inversion,Complex.norm_real,Real.norm_eq_abs] at le
  simp only [norm_mul,tone_unit,mul_one,WeightedSinc.fourier_samples,norm_pow] at le
  exact (le_abs_self _).trans le

/-- Merge: replace the proposal by both independent inputs, keeping the
same exponent on each; retain the other law. -/
theorem merge_integral (w : A → ℝ) (v : B → ℝ) (u : C → ℝ)
    (x : A → ℤ) (y : B → ℤ) (z : C → ℤ) (h r : ℕ) :
    (∫ t in Icc (0:ℝ) 1, ‖WeightedSinc.fourier (prodWeight w v) (fun p => x p.1+y p.2) t‖^h *
      ‖WeightedSinc.fourier u z t‖^r) =
    (∫ t in Icc (0:ℝ) 1, ‖WeightedSinc.fourier w x t‖^h *
      ‖WeightedSinc.fourier v y t‖^h * ‖WeightedSinc.fourier u z t‖^r) := by
  simp only [weighted_fourier_add,norm_mul,mul_pow]

/-- Same-law pair proposal: double the absolute characteristic exponent. -/
theorem sum_integral (w : A → ℝ) (u : C → ℝ)
    (x : A → ℤ) (z : C → ℤ) (h r : ℕ) :
    (∫ t in Icc (0:ℝ) 1, ‖WeightedSinc.fourier (prodWeight w w) (fun p => x p.1+x p.2) t‖^h *
      ‖WeightedSinc.fourier u z t‖^r) =
    (∫ t in Icc (0:ℝ) 1, ‖WeightedSinc.fourier w x t‖^(2*h) *
      ‖WeightedSinc.fourier u z t‖^r) := by
  rw [merge_integral]
  simp only [pow_mul,pow_two, ← mul_pow]

/-- The absolute Fourier error on good frequencies, as obtained from the
actual empirical concentration check, is precisely what transfer needs. -/
theorem empirical_proposal_transfer (w : A → ℝ) (v : B → ℝ) (u : C → ℝ)
    (x : A → ℤ) (y : B → ℤ) (z : C → ℤ) (h r : ℕ)
    (E : Set ℝ) (δ s η : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i = 1)
    (hu : ∀ i, 0 ≤ u i) (hum : ∑ i, u i = 1)
    (hE : MeasurableSet E) (hη : (volume.restrict (Icc (0:ℝ) 1)).real E ≤ η)
    (hδ : 0 ≤ δ) (hs : 0 < s)
    (happrox : ∀ t ∈ Icc (0:ℝ) 1, t ∉ E →
      ‖WeightedSinc.fourier w x t-WeightedSinc.fourier v y t‖ ≤ δ) :
    (∫ t in Icc (0:ℝ) 1, ‖WeightedSinc.fourier w x t‖^h *
      ‖WeightedSinc.fourier u z t‖^r) ≤
      (1+δ/s)^h *(∫ t in Icc (0:ℝ) 1, ‖WeightedSinc.fourier v y t‖^h *
        ‖WeightedSinc.fourier u z t‖^r) + (s+δ)^h + η := by
  apply good_frequency_compare (fun t => ‖WeightedSinc.fourier w x t‖)
    (fun t => ‖WeightedSinc.fourier v y t‖) (fun t => ‖WeightedSinc.fourier u z t‖^r)
    h E δ s η (WeightedSinc.fourier_continuous w x).norm
    (WeightedSinc.fourier_continuous v y).norm ((WeightedSinc.fourier_continuous u z).norm.pow r)
    (fun _ => norm_nonneg _) (fun t => probability_fourier_bound w x t hw hm)
    (fun _ => norm_nonneg _) (fun _ => pow_nonneg (norm_nonneg _) _)
    ((fun t => by simpa using pow_le_pow_left₀ (norm_nonneg _) (probability_fourier_bound u z t hu hum) r)) hE hη hδ hs
  intro t ht he
  have H := norm_le_norm_add_norm_sub (WeightedSinc.fourier v y t) (WeightedSinc.fourier w x t)
  rw [norm_sub_rev] at H
  exact H.trans (add_le_add_right (happrox t ht he) _)

end
end MultiplicationBudget.RollingFourier
