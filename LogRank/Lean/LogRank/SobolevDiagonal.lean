module

public import LogRank.SobolevWeight

/-! Conjugating the merge map changes the norm but preserves the
actual word space. Both diagonal maps are explicit. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Sobolev

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {Z : Type} [Fintype Z] {d k h s N : ℕ}
    {f v : Coef Z d} {t η X b ξ ρ : ℝ} {G H P B : Op Z d}


def down (Z : Type) [Fintype Z] (d : ℕ) : Op Z d :=
  diagonal fun a => w a.val.length

def up (Z : Type) [Fintype Z] (d : ℕ) : Op Z d :=
  diagonal fun a => (w a.val.length)⁻¹

theorem down_symm : (down Z d)ᵀ = down Z d := by rw [down,diagonal_transpose]

theorem up_symm : (up Z d)ᵀ = up Z d := by rw [up,diagonal_transpose]

theorem down_read (x : Coef Z d) (a : Key Z d) :
    (down Z d *ᵥ x) a = w a.val.length * x a := by
  rw [down,mulVec_diagonal]

theorem up_read (x : Coef Z d) (a : Key Z d) :
    (up Z d *ᵥ x) a = (w a.val.length)⁻¹ * x a := by
  rw [up,mulVec_diagonal]

theorem left : up Z d * down Z d = 1 := by
  apply mulVec_injective
  funext x a
  rw [← mulVec_mulVec,up_read,down_read,inv_mul_cancel_left₀ (w_pos _).ne',one_mulVec]

theorem right : down Z d * up Z d = 1 := by
  simpa only [transpose_mul,down_symm,up_symm,transpose_one] using
    congrArg Matrix.transpose (left (Z := Z) (d := d))

theorem down_short : Moment.Contractive (down Z d) := by
  intro x
  change en _ ≤ en _
  rw [en_sum,en_sum]
  refine sum_le_sum fun a _ => ?_
  rw [down_read,mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (w_pos _).le (w_small _))

theorem up_cost : Cost (up Z d) ((4^d:ℝ)^2) := by
  intro x
  rw [en_sum,en_sum,mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [up_read,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr (w_pos _).le)
    (w_inv a.property) _) (sq_nonneg _)

theorem down_clean (x : Coef Z d) :
    clean (down Z d *ᵥ x) = down Z d *ᵥ clean x := by
  funext a
  rw [clean,down_read,down_read,clean,mul_left_comm]

theorem up_clean (x : Coef Z d) :
    clean (up Z d *ᵥ x) = up Z d *ᵥ clean x := by
  funext a
  rw [clean,up_read,up_read,clean,mul_left_comm]

theorem up_one : up Z d *ᵥ Jet.one Z d = Jet.one Z d := by
  funext a
  rw [up_read]
  by_cases he : a = empty Z d
  · simp [he,w,empty]
  simp [Jet.one,he]

end LogRank.Square.Fast.Sobolev
