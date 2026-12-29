module

public import LogRank.AxisSpanner

/-! Every low-rank linear response of a binary table is reproduced by a bounded matrix of the same rank or less. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Axis

open Finset Matrix Module Switchboard LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q a b c d h k m n r p : ℕ}


variable [Fintype Y] [Fintype Z]

theorem lift_rank (g : X → Y → Bool) (D : (X → ℝ) →ₗ[ℝ] (Z → ℝ))
    (hr : (answers (bitMatrix g) D).rank ≤ a) :
    ∃ R : Matrix X Y ℝ, R.rank ≤ a ∧ (∀ x y, |R x y| ≤ a) ∧
      ∀ y, D ((bitMatrix g - R).col y) = 0 := by
  let M := answers (bitMatrix g) D
  obtain ⟨b,u,hu,hb⟩ := bounded_cols M
  let B := (bitMatrix g).submatrix id b
  let R := B * (Matrix.of u)ᵀ
  have he (y : Y) : R.col y = ∑ i, u y i • (bitMatrix g).col (b i) := by
    funext x
    simp only [R,B,col_apply,Matrix.mul_apply,submatrix_apply,id_eq,transpose_apply,
      of_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  refine ⟨R,(rank_mul_le_left _ _).trans (B.rank_le_card_width.trans
    ((Fintype.card_fin _).trans_le hr)),fun x y => ?_,fun y => ?_⟩
  · change |R.col y x| ≤ _
    rw [he,Finset.sum_apply]
    apply (abs_sum_le_sum_abs _ _).trans
    have hh (i : Fin M.rank) :
        |(u y i • (bitMatrix g).col (b i)) x| ≤ 1 := by
      rw [Pi.smul_apply,smul_eq_mul,col_apply,bitMatrix_apply]
      split_ifs <;> simp [hu]
    apply (sum_le_sum (fun i _ => hh i)).trans
    simpa using (show (M.rank:ℝ) ≤ a by exact_mod_cast hr)
  have hs : (bitMatrix g - R).col y = (bitMatrix g).col y - R.col y := rfl
  rw [hs,he,map_sub,map_sum,sub_eq_zero]
  funext z
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul]
  exact (hb z y).symm

end LogRank.Axis
