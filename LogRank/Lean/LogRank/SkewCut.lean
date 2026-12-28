module

public import LogRank.JetDampCut

/-! Asymmetric splitting. The sum of the two one-letter weights is one,
giving simultaneous row and column bounds at every physical length. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
open scoped Classical
variable {Z : Type} {d : ℕ} {a b γ β : ℝ}

theorem skew_split_sum (w : List Z) (hab : a+b = 1) :
    splitSum w (fun u v => a^u.length * b^v.length) = 1 := by
  induction w with
  | nil => simp [splitSum]
  | cons z w ih =>
    have h₁ (u v : List Z) : a^(u.length+1)*b^v.length = a^u.length*b^v.length*a := by
      rw [pow_succ,mul_right_comm]
    have h₂ (u v : List Z) : a^u.length*b^(v.length+1) = a^u.length*b^v.length*b := by
      rw [pow_succ,mul_assoc]
    rw [splitSum]
    simp only [List.length_cons,h₁,h₂,split_mul,ih,one_mul,hab]

variable [Fintype Z]

private theorem skew_head (u v : List Z) (ha : 0 ≤ a)
    (h : ∀ x y : List Z, (∑ w : Key Z d, splitSum w.val (hits x y)) *
      (a^x.length * b^y.length) ≤ 1) :
    (∑ z : Z, ∑ w : Key Z d, splitSum w.val (fun x y => hits u v (z :: x) y)) *
      (a^u.length * b^v.length) ≤ a := by
  cases u with
  | nil => simpa only [head_left_nil,sum_const_zero,zero_mul] using ha
  | cons z u =>
    rw [sum_comm]
    simp only [head_left_cons,sum_ite_eq',mem_univ,ite_true,List.length_cons]
    rw [pow_succ,mul_right_comm (a^u.length),← mul_assoc]
    exact mul_le_of_le_one_left ha (h u v)

theorem skew_split_row (d : ℕ) (u v : List Z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    (∑ w : Key Z d, splitSum w.val (hits u v)) * (a^u.length * b^v.length) ≤ 1 := by
  induction d generalizing a b u v with
  | zero =>
    rw [key_sum_zero]
    change hits u v [] [] * _ ≤ _
    unfold hits
    split
    · next h => obtain ⟨rfl,rfl⟩ := h; simp
    simp
  | succ d ih =>
    rw [key_sum_succ]
    change (hits u v [] [] +
      ∑ z : Z, ∑ w : Key Z d, splitSum (z :: w.val) (hits u v)) * _ ≤ _
    by_cases h : [] = u ∧ [] = v
    · obtain ⟨rfl,rfl⟩ := h
      have he : hits ([] : List Z) [] [] [] = 1 := ite_eq_left ⟨rfl,rfl⟩
      simp only [splitSum,head_flip,head_left_nil,he,sum_const_zero,add_zero,
        List.length_nil,pow_zero,one_mul,le_refl]
    rw [show hits u v [] [] = 0 from ite_eq_right h,zero_add]
    simp only [splitSum,head_flip,sum_add_distrib]
    rw [add_mul]
    have h₁ := skew_head u v ha (fun x y => ih x y ha hb hab)
    have h₂ := skew_head v u hb (fun x y => ih x y hb ha ((add_comm b a).trans hab))
    rw [mul_comm (b^v.length)] at h₂
    exact (add_le_add h₁ h₂).trans_eq hab

def skewCut (Z : Type) (d : ℕ) (γ β : ℝ) [Fintype Z] :=
  damp Z d β * (cut Z d)ᵀ * kronecker (damp Z d γ) (1 : Matrix (Key Z d) (Key Z d) ℝ)

theorem skew_cut_entry (γ β : ℝ) (w : Key Z d) (p : Key Z d × Key Z d) :
    skewCut Z d γ β w p =
      cut Z d p w * ((γ⁻¹ * β⁻¹)^p.1.val.length * (β⁻¹)^p.2.val.length) := by
  have hd : kronecker (damp Z d γ) (1 : Matrix (Key Z d) (Key Z d) ℝ) =
      diagonal (fun q : Key Z d × Key Z d => (γ^q.1.val.length)⁻¹) := by
    ext ⟨i,j⟩ ⟨u,v⟩
    change damp Z d γ i u * (1 : Matrix (Key Z d) (Key Z d) ℝ) j v = _
    by_cases hi : i = u <;> by_cases hj : j = v <;>
      simp [damp,Matrix.one_apply,hi,hj]
  rw [skewCut,hd,mul_diagonal,damp,diagonal_mul,transpose_apply]
  by_cases h : p.1.val.length + p.2.val.length = w.val.length
  · rw [← h,pow_add,mul_inv,mul_pow,inv_pow,inv_pow,inv_pow]
    ring
  rw [show cut Z d p w = 0 from cut_length _ _ _ h,mul_zero,zero_mul,zero_mul]

theorem skew_cut_contractive (Z : Type) [Fintype Z] (d : ℕ) {γ β : ℝ}
    (hγ : 1 ≤ γ) (hβ : β = 1 + γ⁻¹) :
    Moment.Contractive (damp Z d β * (cut Z d)ᵀ *
      kronecker (damp Z d γ) (1 : Matrix (Key Z d) (Key Z d) ℝ)) := by
  have hγ' : 0 < γ := zero_lt_one.trans_le hγ
  have hβ' : 0 < β := by rw [hβ]; positivity
  have he : γ⁻¹ * β⁻¹ + β⁻¹ = 1 := by
    rw [← add_one_mul,add_comm,← hβ,mul_inv_cancel₀ hβ'.ne']
  have hp (w : Key Z d) (p : Key Z d × Key Z d) : 0 ≤ skewCut Z d γ β w p := by
    rw [skew_cut_entry]
    exact mul_nonneg (cut_nonneg _ _) (by positivity)
  have hr (w : Key Z d) : ∑ p, skewCut Z d γ β w p ≤ 1 := by
    simp only [skew_cut_entry]
    exact (cut_read w (fun u v => (γ⁻¹ * β⁻¹)^u.length * (β⁻¹)^v.length)).trans_le
      (skew_split_sum w.val he).le
  have hc (p : Key Z d × Key Z d) : ∑ w, skewCut Z d γ β w p ≤ 1 := by
    simp only [skew_cut_entry,← Finset.sum_mul]
    exact skew_split_row d p.1.val p.2.val (by positivity) (by positivity) he
  intro v
  simpa only [skewCut,one_mul] using schur_test hp hr hc zero_le_one v

end LogRank.Jet
