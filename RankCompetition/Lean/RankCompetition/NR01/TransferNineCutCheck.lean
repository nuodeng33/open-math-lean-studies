module

public import RankCompetition.NR01.TransferNinePaint
public import RankCompetition.NR01.TransferNineCutData
public import RankCompetition.NR01.TransferNineTable

/-! Each proposed row is compared with the full ordered
list computed by propagating its certified signs. -/

@[expose] public section
set_option autoImplicit false
open Finset

namespace RankCompetition.NR01.Odd.Nine.Signs

def checkRow (i : ℕ) : Bool :=
  cuts i == Paint.generated (roster[i]?.getD [])

abbrev Batch (i n : ℕ) := (List.range' i n).all checkRow = true

lemma Batch.combine {i n m : ℕ} (a : Batch i n) (b : Batch (i+n) m) :
    Batch i (n+m) := by
  unfold Batch at *
  rw [← List.range'_append_1,List.all_append,Bool.and_eq_true]
  exact ⟨a,b⟩

set_option maxRecDepth 8192 in
lemma Batch.finish (h : Batch 0 276) (i : Fin 276) :
    cuts i.val = Paint.generated (row i) := by
  have hi : i.val ∈ List.range' 0 276 := by
    rw [List.mem_range']
    exact ⟨i.val,i.isLt,by simp⟩
  have hh : checkRow i.val = true := (List.all_eq_true (l := List.range' 0 276) (p := checkRow)).mp h _ hi
  unfold checkRow at hh
  exact beq_iff_eq.mp hh

end RankCompetition.NR01.Odd.Nine.Signs
