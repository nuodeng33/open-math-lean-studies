module

public import TR03.Budget
public import TR03.Walsh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The constant direction of each group in the real dyadic rotation. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03
open Matrix Finset
variable {ι γ κ ν : Type*} [Fintype γ] [DecidableEq κ]

def coeff (γ : Type*) [Fintype γ] := (Real.sqrt (Fintype.card γ))⁻¹

theorem coeff_sq (γ : Type*) [Fintype γ] :
    coeff γ * coeff γ = (Fintype.card γ : ℝ)⁻¹ := by
  rw [← pow_two,coeff,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]

def mean (e : Space γ κ ν ≃ ι) : Matrix ι κ ℝ :=
  Matrix.of fun x g => if label (e.symm x) = some g then coeff γ else 0

theorem mean_in (e : Space γ κ ν ≃ ι) (i : γ) (b d : κ) :
    mean e (e (.inl (i,b))) d = if b = d then coeff γ else 0 := by simp [mean,label]

theorem mean_out (e : Space γ κ ν ≃ ι) (j : ν) (d : κ) :
    mean e (e (.inr j)) d = 0 := by simp [mean,label]

variable [Fintype κ]

theorem mean_iso [Fintype ι] [Fintype ν] (e : Space γ κ ν ≃ ι) (h : 0 < (Fintype.card γ : ℝ)) :
    (mean e)ᵀ * mean e = 1 := by
  ext b d
  rw [Matrix.mul_apply,Matrix.one_apply,← Equiv.sum_comp e,Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  simp only [transpose_apply,mean_in,mean_out,mul_zero,sum_const_zero,add_zero]
  by_cases he : b = d
  · subst d
    simp [ite_mul,mul_ite,coeff_sq,mul_inv_cancel₀ h.ne']
  simp [mul_ite,ite_mul,he,Ne.symm he]

theorem mean_entry (e : Space γ κ ν ≃ ι) (A : Sq κ) (i j : γ) (b d : κ) :
    (mean e * A * (mean e)ᵀ) (e (.inl (i,b))) (e (.inl (j,d))) =
      (Fintype.card γ : ℝ)⁻¹ * A b d := by
  simp only [Matrix.mul_apply,transpose_apply,mean_in,ite_mul,mul_ite,zero_mul,mul_zero,
    sum_ite_eq,mem_univ,ite_true]
  rw [mul_right_comm,coeff_sq]

variable [DecidableEq ι]

def keep (e : Space γ κ ν ≃ ι) (z : γ) (l : ι → ℝ) (i : ι) :=
  if i ∈ univ.map (Walsh.topEmbedding e z) then l i else 0

omit [Fintype γ] [DecidableEq κ] in
theorem keep_top (e : Space γ κ ν ≃ ι) (z : γ) (l : ι → ℝ) (b : κ) :
    keep e z l (e (.inl (z,b))) = l (e (.inl (z,b))) := by
  exact ite_eq_left (mem_map.mpr ⟨b,mem_univ _,rfl⟩)

omit [Fintype γ] [DecidableEq κ] in
theorem keep_other (e : Space γ κ ν ≃ ι) (z : γ) (l : ι → ℝ)
    {i : Space γ κ ν} (hi : ∀ b, i ≠ .inl (z,b)) : keep e z l (e i) = 0 := by
  apply ite_eq_right
  intro h
  obtain ⟨b,_,hb⟩ := mem_map.mp h
  exact hi b (e.injective hb.symm)

end TR03
