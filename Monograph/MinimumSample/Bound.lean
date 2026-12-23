module

public import MinimumSample.Conditional

@[expose] public section
namespace MultiplicationBudget.MinimumSample
open FrequencyPacking DiscreteFourier Finset MeasureTheory
noncomputable section

open scoped BigOperators
variable {A : Type} [Fintype A] {x : A → ℕ} {w : ℕ → ℝ} {k n : ℕ} {t : ℝ}
variable {B : Type} [Fintype B] {y : B → ℤ} {a : ℤ}


variable [Nonempty A] [NeZero n] {C : ℝ}

lemma one_index (inj : Function.Injective x) (tp : 0 ≤ t) (many : 16*t ≤ n)
    (pos : 0 ≤ C) (mass_bound : ∀ i a, mass y a (x i) ≤ C*weight t x (x i))
    (k : Fin (n+1)) (a : ℤ) :
    (𝔼 p, 𝔼 b, score x y a k p b) ≤ C*2/(Fintype.card A:ℝ) := by
  rw [average_insert k]
  apply le_trans (mean_mono fun p => conditional inj y k p a)
  have each (p : Fin n → A) :
      mass y (a-samples (cast x) n p) (least x p) / (Fintype.card A:ℝ) ≤
        C*weight t x (least x p)/(Fintype.card A:ℝ) := by
    obtain ⟨i,eq⟩ := witnessed x p
    rw [eq]
    exact div_le_div_of_nonneg_right (mass_bound _ _) (by positivity)
  apply le_trans (mean_mono each)
  simp only [div_eq_mul_inv,←Finset.expect_mul,←Finset.mul_expect]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (minimum_cost x tp many) pos) (by positivity)

theorem maximum_atom (inj : Function.Injective x) (tp : 0 ≤ t) (many : 16*t ≤ n)
    (pos : 0 ≤ C) (mass_bound : ∀ i a, mass y a (x i) ≤ C*weight t x (x i)) (a : ℤ) :
    atom (fun u : (Fin (n+1) → A) × B => samples (cast x) (n+1) u.1 + y u.2) a ≤
      ((n+1:ℕ):ℝ)*(C*2/(Fintype.card A:ℝ)) := by
  rw [atom,prod_mean]
  apply le_trans (mean_mono fun p => mean_mono (covered x y a p))
  simp_rw [Finset.expect_sum_comm]
  apply le_trans (sum_le_sum fun k _ => one_index inj tp many pos mass_bound k a)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

end
end MultiplicationBudget.MinimumSample
