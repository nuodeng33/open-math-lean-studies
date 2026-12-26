module

public import TR03.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Determinant sums and the inverse trace under sampling of the complementary block. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03
open Matrix Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k m : ℕ} {l : ι → ℝ}

theorem sum_minors (l : ι → ℝ) (V : Ortho ι) (hk : k ≤ Fintype.card ι) :
    ∑ I ∈ powersetCard k univ, (principal (gram l V) I).det = elem univ k l := by
  have hc : (gram l V).charpoly = (diagonal l).charpoly := by
    rw [gram,charpoly_mul_comm,← Matrix.mul_assoc,orth',Matrix.one_mul]
  have he := congrArg (fun p : Polynomial ℝ => p.coeff (Fintype.card ι - k)) hc
  rw [charpoly_coeff_eq_sum_minors _ k hk, charpoly_coeff_eq_sum_minors _ k hk] at he
  have hf := mul_left_cancel₀ (pow_ne_zero k (by norm_num : (-1:ℝ) ≠ 0)) he
  unfold principal
  refine hf.trans (sum_congr rfl fun I _ => ?_)
  rw [submatrix_diagonal _ _ Subtype.val_injective,det_diagonal]
  exact sum_prod_aux I
where
  sum_prod_aux (I : Finset ι) : (∏ i : I, (l ∘ Subtype.val) i) = ∏ i ∈ I, l i :=
    prod_attach I l

theorem principal_cofactor (B : Sq ι) (I : Finset ι) (i : I) :
    (principal B I).adjugate i i = (principal B (I.erase i.val)).det := by
  let A := B.updateRow i.val (Pi.single i.val 1)
  have hs : (principal B I).updateRow i (Pi.single i 1) = principal A I := by
    ext u v
    simp only [A,principal,submatrix_apply,updateRow_apply,Pi.single_apply,Subtype.ext_iff]
  have he : Matrix.of (I.piecewise A.row (1 : Sq ι).row) =
      Matrix.of ((I.erase i.val).piecewise B.row (1 : Sq ι).row) := by
    ext u v
    by_cases hu : u = i.val
    · subst u
      simp [A,Finset.piecewise,Matrix.row,Matrix.one_apply,i.property,Pi.single_apply,eq_comm]
    · simp [A,Finset.piecewise,Matrix.row,hu]
  rw [adjugate_apply,hs]
  unfold principal
  rw [← det_piecewise_one_eq_submatrix_det,← det_piecewise_one_eq_submatrix_det,he]

theorem inverse_trace_det {B : Sq ι} (hB : B.PosDef) (I : Finset ι) :
    (principal B I).det * invTrace B I = ∑ i ∈ I, (principal B (I.erase i)).det := by
  have hp := (pos_principal hB I).det_pos.ne'
  rw [invTrace,Matrix.trace,mul_sum,← sum_attach I]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply,Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,
    ← mul_assoc,mul_inv_cancel₀ hp,one_mul,principal_cofactor]

theorem sum_flags (F : Finset ι → Finset ι → ℝ) (m : ℕ) :
    ∑ I ∈ powersetCard (m+1) univ, ∑ i ∈ I, F (I.erase i) I =
      ∑ J ∈ powersetCard m univ, ∑ i ∈ Jᶜ, F J (insert i J) := by
  have eq (i : ι) :
      ∑ I ∈ powersetCard (m+1) univ, (if i ∈ I then F (I.erase i) I else 0) =
      ∑ J ∈ powersetCard m univ, (if i ∉ J then F J (insert i J) else 0) := by
    rw [← sum_filter,← sum_filter]
    refine sum_bij' (fun I _ => I.erase i) (fun J _ => insert i J) ?_ ?_ ?_ ?_ ?_
    · intro I hi
      obtain ⟨hI,h⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by
        rw [card_erase_of_mem h,(mem_powersetCard.mp hI).2]; omega⟩, notMem_erase _ _⟩
    · intro J hj
      obtain ⟨hJ,h⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by
        rw [card_insert_of_notMem h,(mem_powersetCard.mp hJ).2]⟩, mem_insert_self _ _⟩
    · exact fun I hi => insert_erase (mem_filter.mp hi).2
    · exact fun J hj => erase_insert (mem_filter.mp hj).2
    · intro I hi
      rw [insert_erase (mem_filter.mp hi).2]
  calc
    _ = ∑ I ∈ powersetCard (m+1) (univ : Finset ι), ∑ i : ι,
        if i ∈ I then F (I.erase i) I else 0 := by
        refine sum_congr rfl fun I _ => ?_
        rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    _ = ∑ J ∈ powersetCard m (univ : Finset ι), ∑ i : ι, if i ∉ J then F J (insert i J) else 0 := by
        rw [sum_comm]
        simp only [eq]
        rw [sum_comm]
    _ = _ := by
        refine sum_congr rfl fun J _ => ?_
        rw [← sum_filter,show univ.filter (fun i => i ∉ J) = Jᶜ by ext; simp]

theorem count_deletions (F : Finset ι → ℝ) (m : ℕ) :
    ∑ I ∈ powersetCard (m+1) univ, ∑ i ∈ I, F (I.erase i) =
      ((Fintype.card ι - m : ℕ) : ℝ) * ∑ J ∈ powersetCard m univ, F J := by
  rw [sum_flags (fun J _ => F J),mul_sum]
  refine sum_congr rfl fun J hJ => ?_
  rw [sum_const,card_compl,(mem_powersetCard.mp hJ).2,nsmul_eq_mul]

theorem count_extensions (F : Finset ι → ℝ) (m : ℕ) :
    ∑ C ∈ powersetCard m univ, ∑ i ∈ Cᶜ, F (insert i C) =
      ((m : ℝ)+1) * ∑ I ∈ powersetCard (m+1) univ, F I := by
  rw [← sum_flags (fun _ J => F J),mul_sum]
  refine sum_congr rfl fun I hI => ?_
  rw [sum_const,(mem_powersetCard.mp hI).2,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

theorem trace_sum (hl : Positive l) (V : Ortho ι) (hm : m+1 ≤ Fintype.card ι) :
    ∑ J ∈ powersetCard (m+1) univ,
       (principal (gram l V) J).det * invTrace (gram l V) J =
        ((Fintype.card ι - m : ℕ) : ℝ) * elem univ m l := by
  simp only [inverse_trace_det (gram_pos hl V)]
  rw [count_deletions (fun J => (principal (gram l V) J).det),sum_minors l V (by omega)]

end TR03
