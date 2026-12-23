module

public import Packing.Sources
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.RCLike.Basic

@[expose] public section
namespace MultiplicationBudget.Packing
open Polynomial CutRanks Variations
noncomputable section

open Finset
open scoped BigOperators ComplexConjugate NNRat

variable {ι κ : Type} [Fintype ι] [Fintype κ]

lemma avg_prod {R : Type} [AddCommMonoid R] [Module ℚ≥0 R] (f : ι × κ → R) :
    (𝔼 p, f p) = 𝔼 i, 𝔼 j, f (i,j) := by
  rw [←Finset.univ_product_univ,Finset.expect_product]

lemma avg_norm (f : ι → ℂ) : ‖𝔼 i, f i‖ ≤ 𝔼 i, ‖f i‖ :=
  RCLike.norm_expect_le (K := ℂ)

lemma avg_real (f : ι → ℝ) : ((𝔼 i, f i : ℝ) : ℂ) = 𝔼 i, (f i : ℂ) := by
  simp only [Fintype.expect_eq_sum_div_card,Complex.ofReal_div,Complex.ofReal_sum,
    Complex.ofReal_natCast]

lemma avg_re (f : ι → ℂ) : (𝔼 i, f i).re = 𝔼 i, (f i).re := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,
    div_eq_mul_inv,div_eq_mul_inv,←Complex.ofReal_natCast,←Complex.ofReal_inv,
    Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.re_sum,Complex.ofReal_re]

lemma avg_conj (f : ι → ℂ) : conj (𝔼 i, f i) = 𝔼 i, conj (f i) := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,
    map_div₀,map_sum,map_natCast]

lemma avg_square (f : ι → ℂ) :
    (↑(‖𝔼 i, f i‖^2) : ℂ) = 𝔼 i, 𝔼 j, f i * conj (f j) := by
  rw [←Complex.normSq_eq_norm_sq,←Complex.mul_conj,avg_conj,Fintype.expect_mul_expect]

lemma avg_le [Nonempty ι] {f : ι → ℝ} {a : ℝ} (h : ∀ i, f i ≤ a) : (𝔼 i, f i) ≤ a :=
  Finset.expect_le univ_nonempty (fun i _ => h i)

lemma avg_ge [Nonempty ι] {f : ι → ℝ} {a : ℝ} (h : ∀ i, a ≤ f i) : a ≤ 𝔼 i, f i :=
  Finset.le_expect univ_nonempty (fun i _ => h i)

lemma avg_mono {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) : (𝔼 i, f i) ≤ 𝔼 i, g i :=
  Finset.expect_le_expect (fun i _ => h i)

lemma avg_pow (f : ι → ℂ) (n : ℕ) :
    (𝔼 i, f i)^n = 𝔼 x : Fin n → ι, ∏ j, f (x j) := by
  rw [Finset.expect_pow,Fintype.piFinset_univ]

end
end MultiplicationBudget.Packing
