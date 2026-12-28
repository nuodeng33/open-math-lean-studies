module

public import LogRank.BandsPairs

/-! At the later stage the selected residual is two thirds of the original column. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Bands

open Finset Matrix Moment Compression Exchange
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

open Jet Square


abbrev minKey (a : A) := single (small a)
abbrev midKey (a : A) := single (mark a)
abbrev major (a : A) := two (left a) (right a)
abbrev minor (a : A) := two (small a) none

theorem last_column (i : ℕ) (l : A → ℕ) (a : A) (w : W A) :
    hankel (witness i l) w (two (mark a) none) =
      scale (i+l a) * (if w = minKey a then 1 else 0) := by
  by_cases he : w = empty _ _
  · rw [he,hankel_empty]
    simp [minKey,single,empty]
  rw [reflect i l _ _ he (by simp [two,empty]),last_row]

theorem last_column' (i : ℕ) (l : A → ℕ) (a : A) (w : W A) :
    hankel (witness i l) w (two none (mark a)) =
      scale (i+l a) * (if w = minKey a then 1 else 0) := by
  by_cases he : w = empty _ _
  · rw [he,hankel_empty]
    simp [minKey,single,empty]
  rw [reflect i l _ _ he (by simp [two,empty]),flip_row i l (mark a) none,last_row]

theorem small_eigen (i : ℕ) (l : A → ℕ) (a : A) :
    let H := hankel (witness i l)
    let u : W A → ℝ := Pi.single (minKey a) 1
    H *ᵥ (Hᵀ *ᵥ u) = (2 * scale (i+l a)^2) • u := by
  dsimp only
  rw [mulVec_single_one]
  ext w
  change (∑ z, hankel (witness i l) w z * hankel (witness i l) (single (small a)) z) = _
  simp only [small_row,twins,mul_add,mul_ite,mul_zero,mul_one,sum_add_distrib,
    sum_ite_eq',mem_univ,ite_true,last_column,last_column',Pi.smul_apply,
    smul_eq_mul,Pi.single_apply]
  split <;> ring

theorem residual (i : ℕ) (l : A → ℕ) (a : A) (w : W A) :
    (1-stage (witness i l) (i+l a)) w (minKey a) =
      if w = minKey a then 2/3 else 0 := by
  have he := Gap.shrink_column (stage_shrink (witness i l) (i+l a)) w _ (small_eigen i l a)
  rw [mulVec_single_one,col_apply,scale_sq,Pi.single_apply] at he
  rw [Matrix.sub_apply,Matrix.one_apply]
  split
  · next hw =>
    rw [ite_eq_left hw] at he
    apply mul_left_cancel₀ (reg_pos (i+l a)).ne'
    linarith only [he]
  next hw =>
    rw [ite_eq_right hw] at he
    apply mul_left_cancel₀ (reg_pos (i+l a)).ne'
    linarith only [he]

end LogRank.Bands
