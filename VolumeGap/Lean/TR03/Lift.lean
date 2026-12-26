module

public import TR03.Flat
public import TR03.Groups
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! An exact real rotation on equal groups and any number of leftover
coordinates. All functions in this file are independent of the selection. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03
open Matrix Finset
variable {ι γ κ ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
  [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]

abbrev Space (γ κ ν : Type*) := (γ × κ) ⊕ ν

def weight (l : ι → ℝ) (D : Sq ι) (x y : ι) := ∑ i, l i * D i x * D i y

theorem gram_weight (l : ι → ℝ) (V : Ortho ι) (i j : ι) :
    gram l V i j = weight l V.val i j := by
  rw [gram,Matrix.mul_apply]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_diagonal,transpose_apply,mul_comm (V.val x i)]

namespace Flat
variable {z : γ} (W : Flat z) (V : Ortho κ) (l : Space γ κ ν → ℝ)

def raw : Sq (Space γ κ ν) :=
  Matrix.of fun
    | .inl (v,b), .inl (u,j) =>
        if v = z then V.val b j else if b = j then W.entry v u else 0
    | .inr i, .inr j => if i = j then Real.sqrt (Fintype.card γ) else 0
    | _,_ => 0

def topSpec (z : γ) (l : Space γ κ ν → ℝ) (b : κ) := l (.inl (z,b))

def noise (u v : γ) (b : κ) :=
  ∑ i ∈ univ.erase z, l (.inl (i,b)) * W.entry i u * W.entry i v

theorem block_weight (u v : γ) (b d : κ) :
    weight l (raw W V) (.inl (u,b)) (.inl (v,d)) =
      gram (topSpec z l) V b d + if b = d then W.noise l u v b else 0 := by
  rw [weight,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [raw,Matrix.of_apply,mul_zero,sum_const_zero,add_zero]
  rw [← add_sum_erase _ _ (mem_univ z),gram_weight]
  congr 1
  · simp [weight,topSpec]
  by_cases h : b = d
  · subst d
    rw [ite_eq_left rfl,noise]
    refine sum_congr rfl fun i hi => ?_
    simp [(mem_erase.mp hi).1,mul_ite,ite_mul]
  rw [ite_eq_right h]
  exact sum_eq_zero fun i hi => by
    simp [(mem_erase.mp hi).1,mul_ite,ite_mul,Ne.symm h]

theorem out_weight (i j : ν) :
    weight l (raw W V) (.inr i) (.inr j) =
      if i = j then (Fintype.card γ : ℝ) * l (.inr i) else 0 := by
  simp only [weight,Fintype.sum_sum_type,raw,of_apply,mul_zero,sum_const_zero,zero_add]
  by_cases h : i = j
  · subst j
    simp [mul_ite,ite_mul]
    rw [mul_assoc,← pow_two,Real.sq_sqrt (Nat.cast_nonneg _),mul_comm]
  simp [mul_ite,ite_mul,h,Ne.symm h]

theorem left_zero (i : γ × κ) (j : ν) :
    weight l (raw W V) (.inl i) (.inr j) = 0 := by
  simp [weight,Fintype.sum_sum_type,raw]

theorem right_zero (i : ν) (j : γ × κ) :
    weight l (raw W V) (.inr i) (.inl j) = 0 := by
  simp [weight,Fintype.sum_sum_type,raw]

theorem scale_orth (x y : Space γ κ ν) :
    weight (fun _ => 1) (raw W V) x y = if x = y then (Fintype.card γ : ℝ) else 0 := by
  rcases x with ⟨u,b⟩|i <;> rcases y with ⟨v,d⟩|j
  · rw [block_weight]
    have hg : gram (fun _ => 1) V = 1 := by rw [gram,diagonal_one,Matrix.mul_one,orth]
    unfold topSpec
    rw [hg,Matrix.one_apply]
    by_cases h : b = d
    · subst d
      simp only [Sum.inl.injEq,Prod.mk.injEq,and_true,noise,one_mul]
      have hu := W.columns u v
      rw [← add_sum_erase _ _ (mem_univ z),W.top,W.top,one_mul] at hu
      exact hu
    simp [h]
  · rw [left_zero]; simp
  · rw [right_zero]; simp
  rw [out_weight]; simp

end Flat
end TR03
