module

public import LogRank.GapResidual

/-! Exact coefficient of the leading filter on the two-letter words. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Gap

open Finset Matrix Moment Compression Exchange
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

open Jet Square

theorem leading (l : ℕ) (i : Bool) :
    let v := vector l
    let y := stage v 0 *ᵥ Pi.single (doubleWord false) 1
    coef l i * (coef l false - v ⬝ᵥ y) = y (doubleWord i) := by
  intro v y
  let p : W → ℝ := Pi.single (doubleWord false) (1:ℝ)
  have h := congrFun ((stage_shrink v 0).normal p) (doubleWord i)
  have he (z : W → ℝ) :
      (hankel v *ᵥ ((hankel v)ᵀ *ᵥ z)) (doubleWord i) = coef l i * (v ⬝ᵥ z) := by
    change (∑ j, hankel (vector l) (doubleWord i) j * ((hankel v)ᵀ *ᵥ z) j) = _
    simp only [degree_two_row,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
    simp only [mulVec,dotProduct,transpose_apply,v,vec_empty_column]
  rw [he,dotProduct_sub,show v ⬝ᵥ p = coef l false by
    simp [p,Pi.single_apply,dotProduct,v,vec_value],show reg 0 = 1 by norm_num [reg,amp,wt],
    one_smul] at h
  exact h

theorem leading_ratio (l : ℕ) :
    (1 + en (vector l)) * stage (vector l) 0 (doubleWord true) (doubleWord false)
      = coef l true * coef l false := by
  have hx := leading l false
  have hy := leading l true
  dsimp only at hx hy
  rw [vec_dot,mulVec_single_one] at hx hy
  rw [en,vec_dot,vec_value,vec_value]
  simp only [col_apply] at hx hy
  linear_combination
    (coef l true * coef l false) * hx +
    (-(1+coef l false * coef l false)) * hy

end LogRank.Gap
