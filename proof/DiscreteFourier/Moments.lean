module

public import DiscreteFourier.Orthogonal

@[expose] public section
namespace MultiplicationBudget.DiscreteFourier
open FrequencyPacking Finset MeasureTheory
noncomputable section

open scoped BigOperators ComplexConjugate NNRat
variable {A B : Type} [Fintype A] [Fintype B] {x : A → ℤ} {y : B → ℤ}
    {f g : ℝ → ℂ}

lemma mean_le [Nonempty A] {v : A → ℝ} {a : ℝ} (h : ∀ i, v i ≤ a) :
    (𝔼 i, v i) ≤ a :=
  Finset.expect_le univ_nonempty (fun i _ => h i)

lemma mean_mono {v w : A → ℝ} (h : ∀ i, v i ≤ w i) :
    (𝔼 i, v i) ≤ 𝔼 i, w i := Finset.expect_le_expect (fun i _ => h i)

lemma square (x : A → ℤ) (t : ℝ) :
    ((‖fourier x t‖^2:ℝ):ℂ) = fourier (fun p : A × A => x p.1 + -x p.2) t := by
  rw [square_identity,fourier_add x (fun i => -x i),fourier_neg]

theorem parseval [Nonempty A] (inj : Function.Injective x) :
    (∫ t in Set.Icc (0:ℝ) 1, ‖fourier x t‖^2) = 1/(Fintype.card A:ℝ) := by
  apply Complex.ofReal_injective
  rw [←integral_complex_ofReal]
  simp_rw [square]
  rw [origin,atom,prod_mean]
  have each (i : A) :
      (𝔼 j, if x i + -x j = 0 then (1:ℝ) else 0) = 1 / (Fintype.card A:ℝ) := by
    classical
    rw [Fintype.expect_eq_sum_div_card]
    simp [←sub_eq_add_neg,sub_eq_zero,inj.eq_iff]
  simp only [each,Fintype.expect_const]

theorem sum_formula (x : A → ℤ) (y : B → ℤ) {b : ℝ → ℝ}
    (rep : ∀ t, fourier y t = b t) :
    (∫ t in Set.Icc (0:ℝ) 1, ‖fourier x t‖^2*b t) =
      𝔼 i, atom (fun p : A × B => x p.1+y p.2) (x i) := by
  let z := fun p : A × (A × B) => -x p.1+(x p.2.1+y p.2.2)
  have form (t : ℝ) : ((‖fourier x t‖^2*b t:ℝ):ℂ) = fourier z t := by
    rw [Complex.ofReal_mul,square_identity,←rep]
    unfold z
    rw [fourier_add (fun i => -x i) (fun p : A × B => x p.1+y p.2),fourier_add x y,fourier_neg]
    ring
  apply Complex.ofReal_injective
  rw [←integral_complex_ofReal]
  simp_rw [form]
  rw [origin,Complex.ofReal_inj,atom,prod_mean]
  apply Finset.expect_congr rfl
  intro i _
  apply Finset.expect_congr rfl
  intro p _
  simp [z,neg_add_eq_zero,eq_comm]

theorem sum_bound [Nonempty A] (x : A → ℤ) (y : B → ℤ) {b : ℝ → ℝ}
    (rep : ∀ t, fourier y t = b t) {u : ℝ}
    (bound : ∀ j, atom (fun p : A × B => x p.1+y p.2) j ≤ u) :
    (∫ t in Set.Icc (0:ℝ) 1, ‖fourier x t‖^2*b t) ≤ u := by
  rw [sum_formula x y rep]
  exact mean_le (fun i => bound (x i))

end
end MultiplicationBudget.DiscreteFourier
