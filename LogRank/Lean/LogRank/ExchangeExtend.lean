module

public import LogRank.ExchangeSites

/-! The same two estimates hold in the tensor product with the unused sites. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Exchange

open Finset Matrix Moment Compression
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

variable [DecidableEq A] {C : J → Matrix I O ℝ}

theorem stack_fields {U : Type} [Fintype U] (F : J → Matrix I O ℝ)
    (h : ∀ x, (∑ j, en (F j *ᵥ x)) ≤ δ^2 * en x) (x : O × U → ℝ) :
    (∑ j, en (stack (F j) U *ᵥ x)) ≤ δ^2 * en x := by
  change (∑ j, test (stack (F j) U) x) ≤ _
  simp only [stack_test]
  rw [sum_comm]
  apply (sum_le_sum (s := univ) fun a _ => h (fun i => x (i,a))).trans_eq
  simp only [← Finset.mul_sum,en,dotProduct,Fintype.sum_prod_type]
  rw [sum_comm]

theorem norm_change {U : Type} [Fintype U] (e : V ≃ U) (x : U → ℝ) :
    en (x ∘ e) = en x := Equiv.sum_comp e (fun i => x i * x i)

theorem slot_trans (a : A) (M : Matrix I O ℝ)
    (x : I × ({j // j ≠ a} → O) → ℝ) :
    (slot a M)ᵀ *ᵥ x =
       (stack Mᵀ ({j // j ≠ a} → O) *ᵥ x) ∘ (Equiv.funSplitAt a O) := by
  funext u
  change ((slot a M)ᵀ u ⬝ᵥ x) = _
  simp only [slot,stack,submatrix_apply,transpose_apply,of_apply,Function.comp_apply,
    mulVec,dotProduct,id_eq]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i.2 = (Equiv.funSplitAt a O u).2
  · rw [ite_eq_left h,ite_eq_left h.symm]
  rw [ite_eq_right h,ite_eq_right (Ne.symm h)]

theorem Bounds.slot (h : Bounds C δ) (a : A) :
    Bounds (fun i => Exchange.slot a (C i)) δ where
  nn := h.nn
  direct := by
    intro x
    simp only [Exchange.slot,submatrix_mulVec_equiv,Function.comp_id]
    have hg := stack_fields (δ := 1) C
      (by simpa only [one_pow,one_mul] using h.direct) (x ∘ (Equiv.funSplitAt a O).symm)
    simpa only [one_pow,one_mul,norm_change] using hg
  rotated := by
    intro x
    simp only [slot_trans,norm_change]
    exact stack_fields (fun j => (C j)ᵀ) h.rotated x

end LogRank.Exchange
