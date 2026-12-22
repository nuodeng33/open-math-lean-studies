module

public import HistoryIndex.Exhaust

/-! Finite enumeration of all histories. An insertion position and a label list need not determine each other. -/

@[expose] public section

namespace MultiplicationBudget.Histories.Index
open Polynomial MultiplicationBudget.Normal Symbolic
noncomputable section

abbrev Placement := ℕ × ℕ × ℕ

def permitted (j : ℕ) := 0 :: (List.range (j+1)).map (fun i => 2^i : ℕ → ℕ)

def placements : List Placement :=
  (List.range 6).flatMap fun j =>
    ((permitted j ×ˢ permitted j).filter fun t => decide (t.1 ≤ t.2)).map (Prod.mk j)

def extras : List Placement :=
  placements.filter fun t => decide (t.2.1+t.2.2 ≤ 2^t.1 ∨ t.1=5)

def record (e : Placement) : History := delayed e.1 e.2.1 e.2.2

def strictRows := table.map Prod.fst

def index : List History := doubles 1 5 :: (strictRows ++ extras.map record)

variable {j a b : ℕ} {h : History}

theorem permitted_iff : a ∈ permitted j ↔ Available j a := by
  simp only [permitted,List.mem_cons,List.mem_map,List.mem_range,Nat.lt_succ_iff,Available]
  exact or_congr Iff.rfl (exists_congr fun _ => and_congr Iff.rfl eq_comm)

theorem placements_iff : (j,a,b) ∈ placements ↔ Fits j a b := by
  simp only [placements,List.mem_flatMap,List.mem_range,List.mem_map,Prod.mk.injEq,
    List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨_,le,_,⟨mem,ord⟩,rfl,rfl⟩
    obtain ⟨ha,hb⟩ := List.mem_product.mp mem
    exact ⟨by omega,ord,permitted_iff.mp ha,permitted_iff.mp hb⟩
  · intro h
    exact ⟨j,Nat.lt_succ_of_le h.pos,(a,b),⟨List.mem_product.mpr
      ⟨permitted_iff.mpr h.left,permitted_iff.mpr h.right⟩,h.ord⟩,rfl,rfl⟩

theorem extras_iff : (j,a,b) ∈ extras ↔ Extra j a b := by
  rw [extras,List.mem_filter,placements_iff,decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.toFits,h.low⟩⟩

theorem strictRows_eq : strictRows = catalogue := by
  rw [strictRows,←table_computed,List.map_map]
  exact List.map_id _

theorem index_iff : h∈index ↔ Admissible h := by
  rw [index,List.mem_cons,List.mem_append,strictRows_eq,List.mem_map,Admissible]
  refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
  constructor
  · rintro ⟨⟨j,a,b⟩,mem,he⟩
    exact ⟨j,a,b,extras_iff.mp mem,he.symm⟩
  · rintro ⟨j,a,b,fit,rfl⟩
    exact ⟨(j,a,b),extras_iff.mpr fit,rfl⟩

theorem index_program_iff : h∈index ↔ h.length≤6 ∧ (programImage h).Nonempty :=
  index_iff.trans admissible_iff

theorem index_witness (hh : h ∈ index) :
    ∃ l : Program, history l=h ∧ l.length≤6 ∧ Evaluates l (X^32) := by
  obtain ⟨l,he,hp,_⟩ := tagged_iff.mp (index_iff.mp hh).witness
  exact ⟨l,he,by rw [←history_length,he]; exact (index_iff.mp hh).length,hp⟩

inductive Kind
  | constant | duplicate | unequal | overshoot
  deriving DecidableEq

def kind (e : Placement) : Kind :=
  if e.2.1=0 then .constant else if 2^e.1 < e.2.1+e.2.2 then .overshoot
  else if e.2.1=e.2.2 then .duplicate else .unequal

def count (k : Kind) := (extras.filter fun e => decide (kind e=k)).length

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem counts :
    placements.length=83 ∧ extras.length=68 ∧
    count .constant=27 ∧ count .duplicate=15 ∧ count .unequal=20 ∧ count .overshoot=6 ∧
    index.length=89 ∧ (index.filter (fun h => decide (h.length=5))).length=1 ∧
    (index.filter (fun h => decide (h.length=6))).length=88 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem index_nodup : index.Nodup := by decide +kernel

end
end MultiplicationBudget.Histories.Index
