module

public import LogRank.ExchangeRotate
public import LogRank.CrossProbe

/-! Act on one named site while retaining all other coordinates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Exchange

open Finset Matrix Moment Compression
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

variable [DecidableEq A]

def slot (a : A) (M : Matrix I O ℝ) :
    Matrix (I × ({j // j ≠ a} → O)) (A → O) ℝ :=
  (stack M ({j // j ≠ a} → O)).submatrix id (Equiv.funSplitAt a O)

def site (a : A) (M : Matrix O O ℝ) : Matrix (A → O) (A → O) ℝ :=
  (stack M ({j // j ≠ a} → O)).submatrix (Equiv.funSplitAt a O) (Equiv.funSplitAt a O)

theorem slot_gram (a : A) (M L : Matrix I O ℝ) :
    (slot a M)ᵀ * slot a L = site a (Mᵀ * L) := by
  ext x y
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [slot,site,submatrix_apply,id_eq,transpose_apply,stack,of_apply,ite_mul,zero_mul,
    sum_ite_eq',mem_univ,ite_true]
  split
  · simp only [Matrix.mul_apply,transpose_apply]
  simp only [mul_zero,sum_const_zero]

theorem site_mul (a : A) (M : Matrix O O ℝ) (f : (A → O) → ℝ) (x : A → O) :
    (site a M *ᵥ f) x = ∑ y, M (x a) y * f (Function.update x a y) := by
  rw [mulVec,dotProduct,← Equiv.sum_comp (Equiv.funSplitAt a O).symm,
    Fintype.sum_prod_type]
  simp only [site,submatrix_apply,Equiv.apply_symm_apply,stack,of_apply,
    ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  refine sum_congr rfl fun y _ => ?_
  have he : (Equiv.funSplitAt a O) (Function.update x a y) =
      (y, (Equiv.funSplitAt a O x).2) := by
    apply Prod.ext
    · exact Function.update_self ..
    exact funext fun i => Function.update_of_ne i.property _ _
  rw [← he,Equiv.symm_apply_apply]
  rfl

theorem site_commute {a b : A} (h : a ≠ b) (K L : Matrix O O ℝ) :
    site a K * site b L = site b L * site a K := by
  apply mulVec_injective
  funext f x
  rw [← mulVec_mulVec,← mulVec_mulVec,site_mul,site_mul]
  simp only [site_mul,Finset.mul_sum,Function.update_of_ne h,Function.update_of_ne h.symm,
    Function.update_comm h]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

end LogRank.Exchange
