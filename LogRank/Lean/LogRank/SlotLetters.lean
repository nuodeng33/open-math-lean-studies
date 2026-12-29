module

public import LogRank.SlotBases
public import LogRank.SlotTable
public import LogRank.PeriodHeight

/-! A Boolean table whose two letter sets use disjoint unbiased bases.
The signed factorization only pays for the common coordinate dimension. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.SlotLetters
open Finset Matrix LogRankConjecture SlotBases

abbrev Letter (s : ℕ) := T s × D s

def H (s : ℕ) (i j : Letter s) : Bool :=
  decide (Real.sqrt (Fintype.card (D s) : ℝ) * (a s i.1 i.2 ⬝ᵥ b s j.1 j.2) = -1)

theorem signal (s : ℕ) (i j : Letter s) :
    Paths.signed (H s) i j =
      Real.sqrt (Fintype.card (D s) : ℝ) * (a s i.1 i.2 ⬝ᵥ b s j.1 j.2) := by
  have h : (Real.sqrt (Fintype.card (D s) : ℝ) * (a s i.1 i.2 ⬝ᵥ b s j.1 j.2)) ^ 2 = 1 := by
    rw [mul_pow,Real.sq_sqrt (by positivity),cross_unbiased]
    field_simp
  simp only [Paths.signed,Matrix.of_apply,H,decide_eq_true_eq]
  rcases sq_eq_one_iff.mp h with he|he <;> rw [he] <;> norm_num

theorem signed_rank (m s : ℕ) :
    (Paths.signed (SlotTable.table m (H s))).rank ≤ m * m * Fintype.card (D s) := by
  let A : Matrix (SlotTable.Input m (Letter s)) (Fin m × Fin m × D s) ℝ :=
    Matrix.of fun x t => if t.1 = x.1 then
      Real.sqrt (Fintype.card (D s) : ℝ) * a s (x.2 t.2.1).1 (x.2 t.2.1).2 t.2.2 else 0
  let B : Matrix (Fin m × Fin m × D s) (SlotTable.Input m (Letter s)) ℝ :=
    Matrix.of fun t y => if t.2.1 = y.1 then b s (y.2 t.1).1 (y.2 t.1).2 t.2.2 else 0
  have he : Paths.signed (SlotTable.table m (H s)) = A * B := by
    ext x y
    change Paths.signed (H s) (x.2 y.1) (y.2 x.1) = _
    rw [signal,Matrix.mul_apply,Fintype.sum_prod_type,sum_eq_single_of_mem x.1 (mem_univ _)]
    · rw [Fintype.sum_prod_type,sum_eq_single_of_mem y.1 (mem_univ _)]
      · simp [A,B,dotProduct,mul_sum,mul_assoc]
      intro q _ hq
      simp [B,hq]
    intro p _ hp
    simp [A,hp]
  rw [he]
  exact (rank_mul_le_left A B).trans (A.rank_le_card_width.trans (by simp [Nat.mul_assoc]))

theorem rank_le (m s : ℕ) :
    (commMatrix (SlotTable.table m (H s))).rank ≤ m * m * Fintype.card (D s) + 1 :=
  (Periods.unsigned_rank _).trans (Nat.succ_le_succ (signed_rank m s))

theorem comm_le (m s : ℕ) :
    detCommComplexity (SlotTable.table m (H s)) ≤ 2 * height m + 3 * s + 4 := by
  refine (SlotTable.comm_le m (H s)).trans ?_
  have h : Fintype.card (Letter s) = 2 ^ (s + 2 * (s + 1)) := by
    rw [Fintype.card_prod,card_T,card_D,pow_add]
  rw [h]
  simp only [height,Nat.log_pow (by decide : 1 < 2)]
  omega

end LogRank.SlotLetters
