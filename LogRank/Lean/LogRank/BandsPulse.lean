module

public import LogRank.BandsResidual

/-! The channel through the common right-hand marker is isolated. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Bands

open Finset Matrix Moment Compression Exchange
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

open Jet Square


def pulse (i : ℕ) (l : A → ℕ) (a : A) := (hankel (witness i l)).col (midKey a)
def level (i h : ℕ) := 2 * scale i ^ 2 + 2 * scale (i+h) ^ 2

theorem pulse_minor (i : ℕ) (l : A → ℕ) (a : A) :
    pulse i l a (minor a) = scale (i+l a) := by
  rw [pulse,col_apply,minor,minor_row]
  simp [midKey]

theorem pulse_dot (i : ℕ) (l : A → ℕ) (a : A) (w : W A → ℝ) :
    w ⬝ᵥ pulse i l a =
      w (major a) * scale i + w (two (right a) (left a)) * scale i +
      (w (minor a) * scale (i+l a) + w (two none (small a)) * scale (i+l a)) := by
  simp only [pulse,dotProduct,col_apply,midKey,marker_column,twins,mul_add,mul_ite,mul_one,
    mul_zero,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]

theorem pulse_image (i : ℕ) (l : A → ℕ) (a : A) :
    (hankel (witness i l))ᵀ *ᵥ pulse i l a =
      level i (l a) • Pi.single (midKey a) 1 := by
  ext w
  rw [mulVec,pulse_dot]
  simp only [transpose_apply,major,minor,flip_row i l (left a) (right a),
    flip_row i l (small a) none,major_row,minor_row,Pi.smul_apply,smul_eq_mul,
    Pi.single_apply,midKey,level]
  split <;> ring

theorem pulse_eigen (i : ℕ) (l : A → ℕ) (a : A) :
    let H := hankel (witness i l)
    H *ᵥ (Hᵀ *ᵥ pulse i l a) = level i (l a) • pulse i l a := by
  dsimp only
  rw [pulse_image,mulVec_smul,mulVec_single_one]
  rfl

end LogRank.Bands
