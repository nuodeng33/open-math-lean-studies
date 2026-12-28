module

public import FrequencyPacking.Main
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section
namespace MultiplicationBudget.DiscreteFourier
open FrequencyPacking Finset MeasureTheory
noncomputable section

open scoped BigOperators ComplexConjugate NNRat
variable {A B : Type} [Fintype A] [Fintype B] {x : A → ℤ} {y : B → ℤ}
    {f g : ℝ → ℂ}

def tone (z : ℤ) (t : ℝ) := phase (t*z)

def fourier (x : A → ℤ) (t : ℝ) := 𝔼 i, tone (x i) t

def Spectral (f : ℝ → ℂ) :=
  ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A) (x : A → ℤ), f = fourier x

lemma tone_unit (z : ℤ) (t : ℝ) : ‖tone z t‖ = 1 := phase_unit _

lemma tone_zero (t : ℝ) : tone 0 t = 1 := by simp [tone,phase_zero]

lemma tone_add (z w : ℤ) (t : ℝ) : tone (z+w) t = tone z t*tone w t := by
  rw [tone,tone,tone,Int.cast_add,mul_add,phase_add]

lemma tone_neg (z : ℤ) (t : ℝ) : tone (-z) t = conj (tone z t) := by
  rw [tone,tone,Int.cast_neg,mul_neg,phase_neg]

lemma tone_diff (z : ℤ) (t u : ℝ) : tone z (t-u) = tone z t*conj (tone z u) := by
  rw [tone,tone,tone,sub_mul,sub_eq_add_neg,phase_add,phase_neg]

lemma tone_continuous (z : ℤ) : Continuous (tone z) :=
  continuous_phase.comp (continuous_id.mul continuous_const)

lemma fourier_continuous (x : A → ℤ) : Continuous (fourier x) := by
  unfold fourier
  simp only [Fintype.expect_eq_sum_div_card]
  exact (continuous_finsetSum _ fun _ _ => tone_continuous _).div_const _

lemma fourier_bound [Nonempty A] (x : A → ℤ) (t : ℝ) : ‖fourier x t‖ ≤ 1 := by
  exact (RCLike.norm_expect_le (K := ℂ)).trans
    (Finset.expect_le Finset.univ_nonempty (fun _ _ => (tone_unit _ _).le))

lemma Spectral.continuous (h : Spectral f) : Continuous f := by
  obtain ⟨_,_,_,x,rfl⟩ := h
  exact fourier_continuous x

lemma Spectral.bound (h : Spectral f) (t : ℝ) : ‖f t‖ ≤ 1 := by
  obtain ⟨_,_,_,x,rfl⟩ := h
  exact fourier_bound x t

end
end MultiplicationBudget.DiscreteFourier
