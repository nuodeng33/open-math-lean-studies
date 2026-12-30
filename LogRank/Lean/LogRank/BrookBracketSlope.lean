module

public import LogRank.BrookObservableSlope

/-! Real derivatives of the square and marked quadratic energies. -/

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


variable {t : ℝ} {a : ℝ → FieldOf I} {u : FieldOf I}

theorem sqMean_slope (d : ℕ) (h : ∀ x, Tangent (fun s => a s x) (u x) t) :
    HasDerivAt (fun s => sqMean d (a s)) (2 * bracket d (a t) u) t := by
  simp only [← bracket_self,bracket,Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro j _
  have hr := h (coord j) Complex.reLm
  have hi := h (coord j) Complex.imLm
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,mul_neg,sub_neg_eq_add]
  apply (((hr.mul hr).add (hi.mul hi)).const_mul (prob j)).congr_deriv
  simp only [Complex.reLm_coe,Complex.imLm_coe]
  ring

theorem Tangent.square_slope (ha : Tangent a u t) (d : ℕ) :
    HasDerivAt (fun s => sqMean d (a s * a s)) (4 * bracket d (a t*a t) (a t*u)) t := by
  have hh (x) := ha.coord x
  have hz (x) := (hh x).mul (hh x)
  have he := sqMean_slope (a := fun s => a s * a s) (u := u*a t + a t*u) d hz
  rw [mul_comm u,bracket_add_right] at he
  exact he.congr_deriv (by ring)

theorem vsq_slope {z : ℝ → J → FieldOf I} {y : J → FieldOf I}
    (hz : ∀ j, Tangent (fun s => z s j) (y j) t) (d : ℕ) :
    HasDerivAt (fun s => vsq d (z s)) (2 * ∑ j, bracket d (z t j) (y j)) t := by
  rw [Finset.mul_sum]
  exact HasDerivAt.fun_sum fun j _ => sqMean_slope (a := fun s => z s j)
    (u := y j) d (fun x => (hz j).coord x)

end LogRank.Square.Fast.Brook
