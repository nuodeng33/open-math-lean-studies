module

public import LogRank.GapShape

/-! The output dependence factors through one common vector. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Gap

open Finset Matrix Moment Compression Exchange
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

open Jet Square
variable {Z : Type} [Fintype Z] {v : Key Z 2 → ℝ} {P H C : Op Z 2} {s : ℝ}

theorem formula (H P : Op Z 2) (j i o : Key Z 2) :
    normalized H P j i o =
      (Real.sqrt 3)⁻¹ * ∑ a, shared H o (a,j) * ((1-P) a i) := by
  simp only [normalized,Matrix.smul_apply,slices,of_apply,smul_eq_mul,Exchange.link,
    Matrix.mul_apply,Fintype.sum_prod_type]
  rw [show ((2:ℕ):ℝ) + 1 = 3 by norm_num]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  change (∑ b, shared H o (a,b) * (((1-P) a i) * (1 : Op Z 2) b j)) = _
  simp [Matrix.one_apply,mul_ite]

theorem term (h : H = hankel v * C) (P : Op Z 2) (j i o : Key Z 2) :
    normalized H P j i o =
      ((Real.sqrt 3)⁻¹ * ∑ a, edge v a j * ((1-P) a i)) * C (empty Z 2) o := by
  rw [formula]
  simp only [shared_top h,Finset.mul_sum,Finset.sum_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem clear (h : Probe v s H) (P : Op Z 2) : Uncrossed (normalized H P) := by
  obtain ⟨C,hC,_⟩ := h.factor
  exact rank_one _ _ (term hC.symm P)

end LogRank.Gap
