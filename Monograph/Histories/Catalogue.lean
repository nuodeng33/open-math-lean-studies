module

public import Histories.Schedule

/-! The twenty strict histories and the bounds for their individual output sets. -/

@[expose] public section

namespace MultiplicationBudget.Histories
open Polynomial MultiplicationBudget.Normal Symbolic Rank32
noncomputable section


def labels : Shape → History
  | .square16 => [(1,1),(2,2),(4,4),(4,8),(4,12),(16,16)]
  | .product20 => [(1,1),(2,2),(4,4),(4,8),(8,12),(12,20)]
  | .product24 => [(1,1),(2,2),(4,4),(4,8),(12,12),(8,24)]

def mainLabels := [labels .square16,labels .product20,labels .product24]

def table : List (History × ℕ) :=
  [([(1,1),(1,2),(1,3),(4,4),(8,8),(16,16)],28),
   (  [(1,1),(1,2),(2,2),(4,4),(8,8),(16,16)],28),
   (  [(1,1),(1,2),(2,3),(3,5),(8,8),(16,16)],30),
   (  [(1,1),(1,2),(3,3),(2,6),(8,8),(16,16)],31),
   (  [(1,1),(2,2),(1,4),(4,4),(8,8),(16,16)],30),
   (  [(1,1),(2,2),(2,4),(2,6),(8,8),(16,16)],32),
   (  [(1,1),(2,2),(2,4),(4,4),(8,8),(16,16)],31),
   (  [(1,1),(2,2),(2,4),(4,6),(6,10),(16,16)],32),
   (  [(1,1),(2,2),(2,4),(6,6),(4,12),(16,16)],32),
   (  [(1,1),(2,2),(4,4),(1,8),(8,8),(16,16)],30),
   (  [(1,1),(2,2),(4,4),(2,8),(8,8),(16,16)],32),
   (  [(1,1),(2,2),(4,4),(4,8),(4,12),(16,16)],33),
   (  [(1,1),(2,2),(4,4),(4,8),(8,8),(16,16)],32),
   (  [(1,1),(2,2),(4,4),(4,8),(8,12),(12,20)],33),
   (  [(1,1),(2,2),(4,4),(4,8),(12,12),(8,24)],33),
   (  [(1,1),(2,2),(4,4),(8,8),(1,16),(16,16)],30),
   (  [(1,1),(2,2),(4,4),(8,8),(2,16),(16,16)],31),
   (  [(1,1),(2,2),(4,4),(8,8),(4,16),(16,16)],32),
   (  [(1,1),(2,2),(4,4),(8,8),(8,16),(8,24)],32),
   (  [(1,1),(2,2),(4,4),(8,8),(8,16),(16,16)],32)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem table_computed :
    catalogue.map (fun h => (h,bound h)) = table := by decide +kernel

theorem table_size : table.length=20 ∧ (table.map Prod.fst).Nodup := by decide +kernel

theorem table_filter :
    (table.filter (fun t => decide (t.2=33))).map Prod.fst = mainLabels ∧
    ∀ t ∈ table, t.2 ≤ 33 := by decide +kernel

theorem table_iff {h : History} {k : ℕ} :
    (h,k) ∈ table ↔ h ∈ catalogue ∧ bound h=k := by
  rw [←table_computed]
  simp

theorem strict_parameters {h : History} {k : ℕ} (hm : (h,k) ∈ table) :
    Covered k (Tagged h) := by
  obtain ⟨hc,rfl⟩ := table_iff.mp hm
  exact catalogue_bound hc

theorem small_if_excluded {h : History} (hc : h ∈ catalogue) (hex : h ∉ mainLabels) :
    bound h ≤ 32 := by
  have mem := table_iff.mpr ⟨hc,rfl⟩
  have le : bound h ≤ 33 := table_filter.2 _ mem
  by_contra bad
  apply hex
  rw [←table_filter.1]
  exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨mem,decide_eq_true (by omega : bound h=33)⟩,rfl⟩

theorem strict_excluded {h : History} (hc : h ∈ catalogue) (hex : h ∉ mainLabels) :
    Covered 32 (Tagged h) ∧ interior (closure (image h)) = ∅ := by
  have small := (catalogue_bound hc).weaken (small_if_excluded hc hex)
  exact ⟨small,small.no_interior (by decide)⟩

end
end MultiplicationBudget.Histories
