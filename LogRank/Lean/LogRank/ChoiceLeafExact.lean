module

public import LogRank.ChoiceLeafExactBlock

/-! The direct-sum lower bound is exact. There is no need for a column
of the factorization for the zero letter, which yields a zero response. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ChoiceTree

open Finset Matrix LogRankConjecture
open scoped Classical

theorem leaf_rank_exact (s : ℕ) :
    (commMatrix (leaf s)).rank = (2^s)^2 * (2^(2*s)-1) := by
  refine le_antisymm ?_ (leaf_block_floor s)
  let z : Paths.Bits (2*s) := fun _ => false
  let V := univ.erase z
  let J := Fin (2^s) × Fin (2^s) × ↥V
  let A : Matrix (Leaf s) J ℝ := Matrix.of fun x i =>
    if i.1 = x.1 ∧ i.2.2.val = x.2 (x.1+i.2.1) then 1 else 0
  let B : Matrix J (Leaf s) ℝ := Matrix.of fun i y =>
    if i.2.1 = y.1 then commMatrix (SlotTable.parity (2*s)) i.2.2.val (y.2 (i.1+y.1)) else 0
  have he : commMatrix (leaf s) = A * B := by
    ext x y
    rw [Matrix.mul_apply]
    by_cases h : x.2 (x.1+y.1) = z
    · have hz : commMatrix (leaf s) x y = 0 := by
        simp [commMatrix,leaf,h,z,SlotTable.parity]
      rw [hz]
      symm
      apply sum_eq_zero
      rintro ⟨p,q,a⟩ _
      by_cases hq : q = y.1
      · subst q
        have ha : a.val ≠ z := (mem_erase.mp a.property).1
        simp [A,h,ha]
      simp [B,hq]
    let w : ↥V := ⟨x.2 (x.1+y.1),mem_erase.mpr ⟨h,mem_univ _⟩⟩
    rw [sum_eq_single_of_mem (x.1,y.1,w) (mem_univ _)]
    · simp [A,B,w]
      rfl
    rintro ⟨p,q,a⟩ _ ht
    by_cases hq : q = y.1
    · subst q
      have hv : ¬ (p = x.1 ∧ a.val = x.2 (x.1+y.1)) := by
        rintro ⟨rfl,ha⟩
        have hw : a = w := Subtype.ext ha
        exact ht (by rw [hw])
      simp [A,hv]
    simp [B,hq]
  have hv : V.card = 2^(2*s)-1 := by
    rw [show V = univ.erase z from rfl,card_erase_of_mem (mem_univ _),card_univ]
    simp [Paths.Bits,Paths.Word]
  rw [he]
  apply (rank_mul_le_left A B).trans
  apply (rank_le_card_width A).trans_eq
  simp [J,hv,sq,Nat.mul_assoc]

theorem exact_floor {s : ℕ} (hs : 1 ≤ s) :
    2^(4*s-1) ≤ (commMatrix (leaf s)).rank := by
  apply le_trans _ (leaf_block_floor s)
  rw [← pow_mul,show s*2 = 2*s by omega,show 4*s-1 = 2*s+(2*s-1) by omega,pow_add]
  apply Nat.mul_le_mul_left
  have h : (2:ℕ)^(2*s-1) < 2^(2*s) := Nat.pow_lt_pow_right (by decide) (by omega)
  omega

end LogRank.ChoiceTree
