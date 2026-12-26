module

public import DiscreteFourier.Transform

@[expose] public section
namespace MultiplicationBudget.DiscreteFourier
open FrequencyPacking Finset MeasureTheory
noncomputable section

open scoped BigOperators ComplexConjugate NNRat
variable {A B : Type} [Fintype A] [Fintype B] {x : A → ℤ} {y : B → ℤ}
    {f g : ℝ → ℂ}

lemma prod_mean {R : Type*} [AddCommMonoid R] [Module ℚ≥0 R] (f : A × B → R) :
    (𝔼 p, f p) = 𝔼 i, 𝔼 j, f (i,j) := by
  rw [←Finset.univ_product_univ,Finset.expect_product]

lemma fourier_add (x : A → ℤ) (y : B → ℤ) (t : ℝ) :
    fourier (fun p : A × B => x p.1+y p.2) t = fourier x t * fourier y t := by
  rw [fourier,fourier,fourier,prod_mean,Fintype.expect_mul_expect]
  simp only [tone_add]

lemma fourier_neg (x : A → ℤ) (t : ℝ) :
    fourier (fun i => -x i) t = conj (fourier x t) := by
  simp only [fourier,tone_neg,Fintype.expect_eq_sum_div_card,map_div₀,map_sum,map_natCast]

lemma Spectral.mul (hf : Spectral f) (hg : Spectral g) :
    Spectral (fun t => f t * g t) := by
  obtain ⟨A,_,_,x,rfl⟩ := hf
  obtain ⟨B,_,_,y,rfl⟩ := hg
  exact ⟨A × B,inferInstance,inferInstance,fun p => x p.1+y p.2,
    funext fun t => (fourier_add x y t).symm⟩

lemma Spectral.conjugate (hf : Spectral f) : Spectral (fun t => conj (f t)) := by
  obtain ⟨A,_,_,x,rfl⟩ := hf
  exact ⟨A,inferInstance,inferInstance,fun i => -x i,
    funext fun t => (fourier_neg x t).symm⟩

lemma square_identity (v : ℂ) : ((‖v‖^2:ℝ):ℂ) = v*conj v := by
  rw [←Complex.normSq_eq_norm_sq,Complex.mul_conj]

lemma Spectral.square (hf : Spectral f) : Spectral (fun t => ((‖f t‖^2:ℝ):ℂ)) := by
  simp_rw [square_identity]
  exact hf.mul hf.conjugate

lemma spectral_one : Spectral (fun _ => 1) := by
  exact ⟨Unit,inferInstance,inferInstance,fun _ => 0,by funext t;simp [fourier,tone_zero]⟩

lemma Spectral.pow (hf : Spectral f) (q : ℕ) : Spectral (fun t => f t ^ q) := by
  induction q with
  | zero => simp only [pow_zero];exact spectral_one
  | succ k ih => simp_rw [pow_succ];exact ih.mul hf

lemma spectral_product {α : Type} (U : Finset α) (v : α → ℝ → ℂ)
    (h : ∀ i ∈ U, Spectral (v i)) : Spectral (fun t => ∏ i ∈ U, v i t) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp only [prod_empty];exact spectral_one
  | @insert i U hi ih =>
    simp_rw [prod_insert hi]
    exact (h _ (mem_insert_self ..)).mul (ih fun _ hu => h _ (mem_insert_of_mem hu))

end
end MultiplicationBudget.DiscreteFourier
