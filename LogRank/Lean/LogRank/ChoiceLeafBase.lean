module

public import LogRank.JointAddressPhase
public import LogRank.RowCodesReduced

/-! Local cyclic shifts turn the sum of the addresses into the pair of
opposite addresses in the ordinary two-list protocol. -/

@[expose] public section
set_option autoImplicit false

namespace LogRank.ChoiceTree
open LogRankConjecture

abbrev Leaf (s : ℕ) := Fin (2^s) × JointAddress.Letters (2^s) (2*s)

def leaf (s : ℕ) (x y : Leaf s) : Bool :=
  SlotTable.parity (2*s) (x.2 (x.1+y.1)) (y.2 (x.1+y.1))

private theorem shifted (s : ℕ) :
    leaf s = fun x y => SlotTable.table (2^s) (SlotTable.parity (2*s))
      (x.1,fun i => x.2 (x.1+i)) (y.1,fun j => y.2 (j+y.1)) := rfl

private theorem letters_card (s : ℕ) : Fintype.card (Paths.Bits (2*s)) = 2^(2*s) := by
  simp [Paths.Bits,Paths.Word]

theorem leaf_rank (s : ℕ) : (commMatrix (leaf s)).rank ≤ 2^(4*s) := by
  rw [shifted]
  apply (rank_pullInputs (SlotTable.table (2^s) (SlotTable.parity (2*s)))
    (fun x : Leaf s => (x.1,fun i => x.2 (x.1+i)))
    (fun y : Leaf s => (y.1,fun j => y.2 (j+y.1)))).trans
  apply (SlotTable.rank_le _ _).trans
  rw [letters_card,← pow_add,← pow_add,show s+s+2*s = 4*s by omega]

theorem leaf_cost (s : ℕ) : detCommComplexity (leaf s) ≤ 4*s+4 := by
  rw [shifted]
  refine ((SlotTable.computes (2^s) (SlotTable.parity (2*s))).pullInputs
    (fun x : Leaf s => (x.1,fun i => x.2 (x.1+i)))
    (fun y : Leaf s => (y.1,fun j => y.2 (j+y.1)))).cost_le.trans ?_
  simp only [letters_card,height,Nat.log_pow (by decide : 1 < 2)]
  omega

end LogRank.ChoiceTree
