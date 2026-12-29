module

public import LogRank.PeriodTensor

/-! One positive contraction detects the union of finitely many fixed spaces. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {A B I J G X Y : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  [Fintype G] [Fintype X] [Fintype Y] {p q k t n : ℕ}


def stack (P : I → Matrix J J ℝ) : Matrix (I × J) J ℝ :=
  Matrix.of fun ij k => P ij.1 ij.2 k

theorem stack_en (P : I → Matrix J J ℝ) (w : J → ℝ) :
    en (stack P *ᵥ w) = ∑ i, en (P i *ᵥ w) := by
  simp only [en_sum,Fintype.sum_prod_type]
  rfl

variable {P : I → Matrix J J ℝ} {E : Matrix J J ℝ}

theorem stacked (hp : Shrink (stack P)ᵀ 1 E) (w : J → ℝ) :
    response E w = (∑ i, en (P i *ᵥ (w-E *ᵥ w))) + en (E *ᵥ w) := by
  have h := hp.basic w (w-E *ᵥ w)
  rw [transpose_transpose,← en,stack_en,one_mul,sub_dotProduct] at h
  exact (sub_eq_iff_eq_add.mp h.symm)

theorem stack_max (hp : Shrink (stack P)ᵀ 1 E) (w : J → ℝ) :
    response E w ≤ ∑ i, en (P i *ᵥ w) := by
  have h := hp.minimal w 0
  rw [sub_zero,transpose_transpose,stack_en,stack_en,one_mul,one_mul,
    show en (0 : J → ℝ) = 0 from zero_dotProduct _,add_zero] at h
  exact (stacked hp w).trans_le h

theorem stack_min (hp : Shrink (stack P)ᵀ 1 E) (w : J → ℝ) (i : I)
    (hc : Contractive (P i)) (hf : P i *ᵥ w = w) :
    en w ≤ 2 * response E w := by
  have h := en_add (P i *ᵥ (w-E *ᵥ w)) (P i *ᵥ (E *ᵥ w))
  rw [← Matrix.mulVec_add,sub_add_cancel,hf] at h
  rw [stacked hp]
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add
    (single_le_sum (fun j _ => en_nn (P j *ᵥ (w-E *ᵥ w))) (mem_univ i))
    (hc _)) (by norm_num))

theorem effect (P : I → Matrix J J ℝ) (hc : ∀ i, Contractive (P i)) :
    ∃ E : Matrix J J ℝ, Contractive E ∧ Eᵀ = E ∧
      (∀ w, 0 ≤ response E w) ∧
      (∀ w, response E w ≤ ∑ i, en (P i *ᵥ w)) ∧
      (∀ w, ∀ i, P i *ᵥ w = w → en w ≤ 2 * response E w) := by
  obtain ⟨E,h⟩ := shrink_exists (stack P)ᵀ (by norm_num : (0:ℝ) < 1)
  refine ⟨E,h.short,h.symmetric,fun w => ?_,stack_max h,fun w i => stack_min h w i (hc i)⟩
  rw [stacked h]
  exact add_nonneg (sum_nonneg (fun _ _ => en_nn _)) (en_nn _)

end LogRank.Periods
