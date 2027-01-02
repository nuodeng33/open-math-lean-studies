import OuterChange

noncomputable section
namespace Outer

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

theorem scaled (A : Matrix I I ℂ) (w : (J → I) → ℂ)
    (c : I → ℝ) (pos : ∀ i, 0 ≤ c i) (D : ℝ)
    (dual : ∀ i j, c i * ‖A i j‖ ≤ D)
    (q : J → I) :
    (∏ j, c (q j)) * ‖action A w q‖ ≤
      D ^ Fintype.card J * ∑ z, ‖w z‖ := by
  unfold action
  apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _)
    (Finset.prod_nonneg (fun i _ => pos (q i))))
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  rw [norm_mul, norm_prod, ← mul_assoc, ← Finset.prod_mul_distrib]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa only [Finset.prod_const,Finset.card_univ] using
    Finset.prod_le_prod₀ (s := Finset.univ)
      (f := fun j => c (q j) * ‖A (q j) (p j)‖) (g := fun _ => D)
      (fun j _ => mul_nonneg (pos _) (norm_nonneg _))
      (fun j _ => dual (q j) (p j))

theorem price [DecidableEq I] (A B : Matrix I I ℂ) (inverse : A * B = 1)
    (coeff : (J → I) → ℤ) (c : I → ℝ) (pos : ∀ i, 0 ≤ c i) (D : ℝ)
    (dual : ∀ i j, c i * ‖A i j‖ ≤ D) :
    let w := action B (fun p => (coeff p : ℂ))
    (∑ q, (∏ j, c (q j)) * |(coeff q : ℝ)|) ≤
       (Fintype.card (J → I) : ℝ) * (D ^ Fintype.card J * ∑ z, ‖w z‖) := by
  intro w
  have step : ∀ q, (∏ j, c (q j)) * |(coeff q : ℝ)| ≤
      D ^ Fintype.card J * ∑ z, ‖w z‖ := by
    intro q
    have e := scaled A w c pos D dual q
    dsimp only [w] at e
    rw [reverse A B inverse, Complex.norm_intCast] at e
    exact e
  simpa only [Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_card_nsmul Finset.univ _ _ (fun q _ => step q)

end Outer
