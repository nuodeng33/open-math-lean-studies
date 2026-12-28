module

public import DiscreteFourier.Products

@[expose] public section
namespace MultiplicationBudget.DiscreteFourier
open FrequencyPacking Finset MeasureTheory
noncomputable section

open scoped BigOperators ComplexConjugate NNRat
variable {A B : Type} [Fintype A] [Fintype B] {x : A → ℤ} {y : B → ℤ}
    {f g : ℝ → ℂ}

def tossed (x : A → ℤ) (y : B → ℤ) (p : Bool × A × B) :=
  if p.1 then y p.2.2 else x p.2.1

lemma toss [Nonempty A] [Nonempty B] (x : A → ℤ) (y : B → ℤ) (t : ℝ) :
    fourier (tossed x y) t = (fourier x t+fourier y t)/2 := by
  rw [fourier,prod_mean,Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
  simp only [tossed,prod_mean,ite_true,Bool.false_eq_true,ite_false,Fintype.expect_const,
    Fintype.card_bool,Nat.cast_ofNat]
  rw [add_comm]
  rfl

theorem Spectral.mix (hf : Spectral f) (hg : Spectral g) :
    Spectral (fun t => (f t+g t)/2) := by
  obtain ⟨A,_,_,x,rfl⟩ := hf
  obtain ⟨B,_,_,y,rfl⟩ := hg
  exact ⟨Bool × A × B,inferInstance,inferInstance,tossed x y,funext fun t => (toss x y t).symm⟩

lemma tone_sum {α : Type} (s : Finset α) (z : α → ℤ) (t : ℝ) :
    tone (∑ i ∈ s, z i) t = ∏ i ∈ s, tone (z i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tone_zero]
  | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,tone_add,ih]

def samples (x : A → ℤ) (q : ℕ) (g : Fin q → A) := ∑ j, x (g j)

theorem fourier_samples (x : A → ℤ) (q : ℕ) (t : ℝ) :
    fourier (samples x q) t = fourier x t ^ q := by
  rw [fourier,fourier,Finset.expect_pow,Fintype.piFinset_univ]
  simp_rw [samples,tone_sum]

end
end MultiplicationBudget.DiscreteFourier
