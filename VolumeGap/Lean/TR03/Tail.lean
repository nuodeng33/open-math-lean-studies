module

public import TR03.Competition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Bounds ensuring that the supremum is well defined in ℝ. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03
open Matrix Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {l : ι → ℝ} {k n : ℕ}

theorem gram_one (l : ι → ℝ) : gram l 1 = diagonal l := by
  change (1 : Sq ι)ᵀ * diagonal l * 1 = _
  rw [transpose_one,Matrix.one_mul,Matrix.mul_one]

theorem err_diagonal (hl : Positive l) (I : Finset ι) :
    err (diagonal l) I = ∑ i ∈ Iᶜ, l i := by
  rw [← gram_one l,err_compl hl,gram_one,invTrace,principal,
    submatrix_diagonal _ _ Subtype.val_injective]
  have he : (diagonal (recip l ∘ (Subtype.val : ↥(Iᶜ : Finset ι) → ι)))⁻¹ =
      diagonal (l ∘ Subtype.val) := by
    apply inv_eq_left_inv
    rw [diagonal_mul_diagonal]
    simp only [Function.comp_apply,recip,mul_inv_cancel₀ (hl _).ne',diagonal_one]
  rw [he,trace_diagonal]
  exact sum_finset_coe l _

theorem elem_tail (hl : Positive l) (A : Pick ι k) :
    elem univ (k+1) l ≤ (∑ i ∈ A.valᶜ, l i) * elem univ k l := by
  let F (J I : Finset ι) := if I \ J ⊆ A.val then (0:ℝ) else ∏ i ∈ I, l i
  have hf (J I : Finset ι) : 0 ≤ F J I := by
    unfold F
    split
    · exact le_rfl
    exact prod_nonneg fun i _ => (hl i).le
  calc
    _ ≤ ∑ I ∈ powersetCard (k+1) univ, ∑ i ∈ I, F (I.erase i) I := by
      refine sum_le_sum fun I hi => ?_
      obtain ⟨i,hI,ha⟩ := exists_mem_notMem_of_card_lt_card
        (show A.val.card < I.card by rw [A.property,(mem_powersetCard.mp hi).2]; omega)
      have he : ¬ I \ I.erase i ⊆ A.val := fun he =>
        ha (he (mem_sdiff.mpr ⟨hI,notMem_erase _ _⟩))
      have hu := single_le_sum (f := fun i => F (I.erase i) I) (fun i _ => hf _ _) hI
      have hh : F (I.erase i) I = ∏ j ∈ I, l j := ite_eq_right he
      exact hh.ge.trans hu
    _ ≤ _ := by
      rw [sum_flags]
      unfold elem
      rw [mul_sum]
      refine sum_le_sum fun J _ => ?_
      rw [sum_mul]
      calc
        _ = ∑ i ∈ Jᶜ.filter (fun i => i ∈ A.valᶜ), l i * ∏ u ∈ J, l u := by
          rw [sum_filter]
          refine sum_congr rfl fun i hi => ?_
          have hu := mem_compl.mp hi
          have hd : insert i J \ J = {i} := by ext j; by_cases h : j = i <;> simp [h,hu]
          unfold F
          rw [hd]
          by_cases h : i ∈ A.val <;> simp [h,prod_insert hu]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg
          (fun i hi => (mem_filter.mp hi).2) (fun i _ _ =>
            mul_nonneg (hl i).le (prod_nonneg fun j _ => (hl j).le))

theorem y_le_tail (hl : Positive l) (A : Pick ι k) :
    y k l ≤ (k + 1 : ℝ) * ∑ i ∈ A.valᶜ, l i := by
  have hk : k ≤ Fintype.card ι := A.property ▸ card_le_univ A.val
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (elem_top_pos hl hk)).mpr (elem_tail hl A))
    (by positivity)

theorem y_le_mul_x (hl : Positive l) (hk : k ≤ Fintype.card ι) :
    y k l ≤ (k + 1 : ℝ) * x k l := by
  obtain ⟨I,hI⟩ := (x_le_iff hl hk _).mp le_rfl 1
  rw [gram_one,err_diagonal hl] at hI
  exact (y_le_tail hl I).trans (mul_le_mul_of_nonneg_left hI (by positivity))

theorem ratios_bdd (hk : k < n) : BddAbove (ratios n k) := by
  have hs : k < Fintype.card (Fin n) := by simpa using hk
  refine ⟨(k+1:ℝ),?_⟩
  rintro _ ⟨l,hl,rfl⟩
  exact (div_le_iff₀ (x_pos hl hs)).mpr (y_le_mul_x hl hs.le)

theorem ratio_le_R (hk : k < n) {l : Fin n → ℝ} (hl : Positive l) :
    y k l / x k l ≤ R n k := le_csSup (ratios_bdd hk) ⟨l,hl,rfl⟩

theorem R_basic (hk : k < n) : 1 ≤ R n k ∧ R n k ≤ (k+1:ℝ) := by
  have hs : k < Fintype.card (Fin n) := by simpa using hk
  have hp : Positive (fun _ : Fin n => (1:ℝ)) := fun _ => one_pos
  constructor
  · exact le_trans ((le_div_iff₀ (x_pos hp hs)).mpr (by rw [one_mul]; exact x_le_y hp hs))
      (ratio_le_R hk hp)
  refine csSup_le ⟨_,_,hp,rfl⟩ ?_
  rintro _ ⟨l,hl,rfl⟩
  exact (div_le_iff₀ (x_pos hl hs)).mpr (y_le_mul_x hl hs.le)

end TR03
