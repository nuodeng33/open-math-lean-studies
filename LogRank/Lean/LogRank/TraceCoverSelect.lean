module

public import LogRank.TraceCoverWords

/-! Restrict the common Gram expansion to a prescribed set of words and charge only their count. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.TraceCover

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q n r k h d m u l g a : ℕ}
open Angle Real
variable [Fintype X] [Fintype Y] [Fintype Z]
variable {t b c : ℝ} {f : X → Y → Bool} {z : X → Z → ℝ}

def select (s : Finset (Fin k → Z)) (t : ℝ) (z : X → Z → ℝ) :=
  ((k.factorial:ℝ)⁻¹*t^k) • ∑ p ∈ s, vecMulVec ((rawProduct z k).col p) ((rawProduct z k).col p)

variable {s : Finset (Fin k → Z)}

omit [Fintype Z] [Fintype X] in
theorem select_eval (s : Finset (Fin k → Z)) (z : X → Z → ℝ) (t : ℝ) (i j : X) :
    select s t z i j =
      ((k.factorial:ℝ)⁻¹*t^k)*(∑ p ∈ s, ∏ m, z i (p m)*z j (p m)) := by
  simp only [select,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,vecMulVec_apply,
    col_apply,rawProduct,Matrix.of_apply,prod_mul_distrib]

omit [Fintype X] in
theorem select_all (z : X → Z → ℝ) (t : ℝ) (k : ℕ) :
    select (univ : Finset (Fin k → Z)) t z = term (base t z) k := by
  ext i j
  rw [select_eval,term,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,base_entry,
    mul_pow,dotProduct,Fintype.sum_pow]
  ring

omit [Fintype X] in
theorem select_lower (ht : 0 ≤ t) (z : X → Z → ℝ) (s : Finset (Fin k → Z)) :
    (term (base t z) k - select s t z).PosSemidef := by
  rw [← select_all,select,select,← smul_sub,← sum_sdiff_eq_sub (subset_univ s)]
  exact (posSemidef_sum _ fun _ _ => outer _).smul (by positivity)

omit [Fintype Z] in
theorem select_rank (s : Finset (Fin k → Z)) (z : X → Z → ℝ) (t : ℝ) :
    (-(select s t z)).rank ≤ s.card := by
  let U := (rawProduct z k).submatrix id (Subtype.val : ↥s → Fin k → Z)
  have h : -select s t z = ((-((k.factorial:ℝ)⁻¹*t^k)) • U)*Uᵀ := by
    ext i j
    rw [Matrix.neg_apply,select_eval,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,
      Matrix.mul_apply,← sum_coe_sort]
    simp only [U,submatrix_apply,rawProduct,Matrix.of_apply,transpose_apply,id_eq,prod_mul_distrib]
    ring
  rw [h]
  exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans_eq (Fintype.card_coe _))

end LogRank.TraceCover
