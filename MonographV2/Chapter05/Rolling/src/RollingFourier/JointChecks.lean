module
public import RollingFourier.Prefixes

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open MeasureTheory Finset WeightedSinc OriginalOuter
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- Probability that any allowed prefix in the supplied proposal list
fails the Fourier-frequency check. This is the actual common-list
finite union, including the potential random prefix size after rejection. -/
theorem all_prefix_frequency_checks (w : A → ℝ) (x : A → ℤ)
    (hw : ∀ a, 0 ≤ w a) (hm : ∑ a, w a = 1)
    (N : ℕ) (S : Finset ℕ) (hS : ∀ T ∈ S, 0 < T ∧ T ≤ N)
    (δ η : ℝ) (hδ : 0 ≤ δ) (hη : 0 < η) :
    (Measure.pi (fun _ : Fin N => (lawPMF w hw hm).toMeasure)).real
      (⋃ T ∈ S, {ω | ∃ h : T ≤ N,
        η ≤ (volume.restrict (Set.Icc (0:ℝ) 1)).real
          {t | δ ≤ ‖WeightedSinc.fourier (prefixWeight : Fin T → ℝ)
            (fun i => x (ω (Fin.castLE h i))) t - WeightedSinc.fourier w x t‖}}) ≤
      ∑ T ∈ S, (4*Real.exp (-(T:ℝ)*δ^2/8))/η := by
  exact iid_prefix_union (lawPMF w hw hm) N S (fun T hT => (hS T hT).2)
    (fun T => {ω | η ≤ (volume.restrict (Set.Icc (0:ℝ) 1)).real
      {t | δ ≤ ‖WeightedSinc.fourier (prefixWeight : Fin T → ℝ) (x ∘ ω) t -
        WeightedSinc.fourier w x t‖}})
    (fun T => (4*Real.exp (-(T:ℝ)*δ^2/8))/η)
    (fun T hT => empirical_frequency_check w x hw hm T (hS T hT).1 δ η hδ hη)

/-- Probability that any possible integer sum in a prescribed finite
set and any allowed prefix fails the actual merge check. The set of
possible sums is fixed before later acceptance conditions. -/
theorem all_prefix_merge_checks (w : A → ℝ) (x : A → ℤ)
    (v : B → ℝ) (y : B → ℤ) (b D δ : ℝ)
    (hw : ∀ a, 0 ≤ w a) (hm : ∑ a, w a = 1)
    (hv : ∀ a, 0 ≤ v a) (hvm : ∑ a, v a = 1)
    (hcap : ∀ z, OriginalOuter.atom w x z ≤ b)
    (hOld : ∀ z, OriginalOuter.atom v y z ≤ D)
    (hD : 0 < D) (hδ : 0 ≤ δ)
    (N : ℕ) (S : Finset ℕ) (hS : ∀ T ∈ S, 0 < T ∧ T ≤ N) (V : Finset ℤ) :
    (Measure.pi (fun _ : Fin N => (lawPMF w hw hm).toMeasure)).real
      (⋃ T ∈ S, {ω | ∃ h : T ≤ N, ∃ z ∈ V,
        b+δ ≤ (∑ i : Fin T, OriginalOuter.atom v y (z-x (ω (Fin.castLE h i))))/(T:ℝ)}) ≤
      ∑ T ∈ S, (V.card:ℝ)*Real.exp (-(T:ℝ)*δ^2/(2*D^2)) := by
  apply iid_prefix_union (lawPMF w hw hm) N S (fun T hT => (hS T hT).2)
    (fun T => {ω | ∃ z ∈ V, b+δ ≤ (∑ i : Fin T, OriginalOuter.atom v y (z-x (ω i)))/(T:ℝ)})
    (fun T => (V.card:ℝ)*Real.exp (-(T:ℝ)*δ^2/(2*D^2)))
  intro T hT
  rw [show {ω : Fin T → A | ∃ z ∈ V, b+δ ≤ (∑ i : Fin T, OriginalOuter.atom v y (z-x (ω i)))/(T:ℝ)} =
    ⋃ z ∈ V, {ω | b+δ ≤ (∑ i : Fin T, OriginalOuter.atom v y (z-x (ω i)))/(T:ℝ)} by
      ext ω; simp]
  apply (measureReal_biUnion_finset_le V _).trans
  rw [← nsmul_eq_mul,← Finset.sum_const]
  exact sum_le_sum fun z _ => merge_empirical_tail w x v y b D δ hw hm hv hvm hcap hOld hD hδ T (hS T hT).1 z

end
end MultiplicationBudget.RollingFourier
