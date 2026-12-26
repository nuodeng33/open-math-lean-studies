module
public import RollingFourier.RejectionCost

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset MeasureTheory WeightedSinc OriginalOuter DiscreteFourier
noncomputable section

/-- One real §5 full-product replacement. Both finite samples and the
actual independent proposal measure use their own finite supports.
All other even factors are retained exactly. The cost and error are
explicit, so the backward trace can use Iteration.backward_cost. -/
theorem rolling_one_step {A : Type} [Fintype A] [DecidableEq A]
    (S : Finset A) (hp : 0 < S.card) (Z : ℕ) (hT : Fintype.card A = S.card+Z)
    (x : A → ℤ) (h : ℕ) (M : Law) (p : ℕ → Law) (q : ℕ → ℕ) (m : ℕ)
    (E : Set ℝ) (δ s η : ℝ)
    (hE : MeasurableSet E) (hη : (volume.restrict (Set.Icc (0:ℝ) 1)).real E ≤ η)
    (hδ : 0 ≤ δ) (hs : 0 < s)
    (happrox : ∀ t ∈ Set.Icc (0:ℝ) 1, t ∉ E →
      ‖WeightedSinc.fourier (prefixWeight : A → ℝ) x t-M.phi t‖ ≤ δ) :
    (∫ t in Set.Icc (0:ℝ) 1, ‖WeightedSinc.fourier (retainedWeight S) x t‖^(2*h) *
      (∏ i ∈ range m, ‖(p i).phi t‖^(2*q i))) ≤
      (1+(Z:ℝ)/S.card)^(2*h) *
      ((1+δ/s)^(2*h) * (∫ t in Set.Icc (0:ℝ) 1, ‖M.phi t‖^(2*h) *
      (∏ i ∈ range m, ‖(p i).phi t‖^(2*q i))) + (s+δ)^(2*h) + η) := by
  obtain ⟨v,hv⟩ := encode_even_factors p q m
  have hA : 0 < Fintype.card A := hp.trans_le (card_le_univ S)
  have hfirst := retained_product_integral S hp Z hT x h p q m
  have hsecond := empirical_proposal_transfer (prefixWeight : A → ℝ) M.w v.w
    x M.x v.x (2*h) 2 E δ s η prefix_nonneg (prefix_total hA)
    v.nonneg v.total hE hη hδ hs happrox
  change (∫ t in Set.Icc (0:ℝ) 1, ‖WeightedSinc.fourier (prefixWeight : A → ℝ) x t‖^(2*h) * ‖v.phi t‖^2) ≤
    (1+δ/s)^(2*h) * (∫ t in Set.Icc (0:ℝ) 1, ‖M.phi t‖^(2*h)* ‖v.phi t‖^2) + (s+δ)^(2*h) + η at hsecond
  simp_rw [hv] at hsecond
  exact hfirst.trans (mul_le_mul_of_nonneg_left hsecond (by positivity))

end
end MultiplicationBudget.RollingFourier
