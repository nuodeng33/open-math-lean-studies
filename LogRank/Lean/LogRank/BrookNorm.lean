module

public import LogRank.BrookBase

/-! Real polarization on the finite quadrature, without a degree restriction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {I J U V : Type} [Fintype I] [Fintype J] [Fintype U] [Fintype V]
    {d k m n : ℕ}


theorem bracket_symm (d : ℕ) (F G : FieldOf I) : bracket d F G = bracket d G F := by
  unfold bracket
  refine sum_congr rfl fun x _ => ?_
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem bracket_self (d : ℕ) (F : FieldOf I) : bracket d F F = sqMean d F := by
  simp only [bracket,sqMean,Complex.mul_conj,Complex.ofReal_re]

theorem bracket_add_left (d : ℕ) (F G H : FieldOf I) :
    bracket d (F+G) H = bracket d F H + bracket d G H := by
  simp only [bracket,Pi.add_apply,add_mul,Complex.add_re,mul_add,sum_add_distrib]

theorem bracket_add_right (d : ℕ) (F G H : FieldOf I) :
    bracket d F (G+H) = bracket d F G + bracket d F H := by
  rw [bracket_symm,bracket_add_left,bracket_symm d G,bracket_symm d H]

theorem bracket_sub_left (d : ℕ) (F G H : FieldOf I) :
    bracket d (F-G) H = bracket d F H - bracket d G H := by
  simp only [bracket,Pi.sub_apply,sub_mul,Complex.sub_re,mul_sub,sum_sub_distrib]

theorem bracket_sub_right (d : ℕ) (F G H : FieldOf I) :
    bracket d F (G-H) = bracket d F G - bracket d F H := by
  rw [bracket_symm,bracket_sub_left,bracket_symm d G,bracket_symm d H]

theorem bracket_smul_left (d : ℕ) (c : ℝ) (F G : FieldOf I) :
    bracket d ((c:ℂ) • F) G = c * bracket d F G := by
  unfold bracket
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,Complex.re_ofReal_mul]
  ring

theorem bracket_smul_right (d : ℕ) (c : ℝ) (F G : FieldOf I) :
    bracket d F ((c:ℂ) • G) = c * bracket d F G := by
  rw [bracket_symm,bracket_smul_left,bracket_symm d G]

omit [Fintype J] in
theorem bracket_sum_left (d : ℕ) (s : Finset J) (X : J → FieldOf I) (F : FieldOf I) :
    bracket d (∑ j ∈ s, X j) F = ∑ j ∈ s, bracket d (X j) F := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bracket]
  | @insert a t ha ih =>
    rw [sum_insert ha,sum_insert ha,bracket_add_left,ih]

omit [Fintype J] in
theorem bracket_sum_right (d : ℕ) (s : Finset J) (X : J → FieldOf I) (F : FieldOf I) :
    bracket d F (∑ j ∈ s, X j) = ∑ j ∈ s, bracket d F (X j) := by
  rw [bracket_symm,bracket_sum_left]
  exact sum_congr rfl fun j _ => bracket_symm _ _ _

@[simp] theorem bracket_zero_left (d : ℕ) (F : FieldOf I) : bracket d 0 F = 0 := by
  simp [bracket]

@[simp] theorem bracket_zero_right (d : ℕ) (F : FieldOf I) : bracket d F 0 = 0 := by
  rw [bracket_symm,bracket_zero_left]

end LogRank.Square.Fast.Brook
