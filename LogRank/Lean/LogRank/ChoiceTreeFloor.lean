module

public import LogRank.ChoiceLeaf
public import LogRank.ChoiceTreeStep

/-! A constant word of each value exhibits the full Walsh sign table as a restriction of the leaf. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ChoiceTree

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairBlock JointAddress JointSelect
variable {s ℓ j p v : ℕ} {t ε : ℝ}

theorem leaf_floor (hs : 1 ≤ s) : 2^s ≤ (commMatrix (leaf s)).rank := by
  let A := Charts.walsh (2*s)
  have he : A * (((2:ℝ)^(2*s))⁻¹ • A) = 1 := by
    rw [Matrix.mul_smul,show A*A = _ from Walsh.square (2*s),smul_smul,
      inv_mul_cancel₀ (by positivity),one_smul]
  have hr : Fintype.card (Paths.Bits (2*s)) ≤ A.rank := by
    simpa only [he,rank_one] using rank_mul_le_left A (((2:ℝ)^(2*s))⁻¹ • A)
  have hf := Paths.signed_rank (SlotTable.parity (2*s))
  rw [SlotTable.signed_parity,← matrix_eq] at hf
  let l : Paths.Bits (2*s) → Leaf s := fun i => (0,fun _ => i)
  have ht : (commMatrix (SlotTable.parity (2*s))).rank ≤ (commMatrix (leaf s)).rank :=
    rank_pullInputs (leaf s) l l
  have hj := hr.trans (hf.trans (Nat.succ_le_succ ht))
  rw [show Fintype.card (Paths.Bits (2*s)) = 2^(2*s) by simp [Paths.Bits,Paths.Word]] at hj
  have hz : (2:ℕ)^s < 2^(2*s) := Nat.pow_lt_pow_right (by decide) (by omega)
  omega

end LogRank.ChoiceTree
