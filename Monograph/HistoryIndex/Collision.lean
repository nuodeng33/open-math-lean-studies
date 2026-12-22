module

public import HistoryIndex.Enumeration

/-! Why 83 insertions give 68 new histories. The extra 15 are ten strict paths and five duplicate descriptions. -/

@[expose] public section

namespace MultiplicationBudget.Histories.Index
open Polynomial MultiplicationBudget.Normal Symbolic
noncomputable section

def omitted := placements.filter fun e => decide (2^e.1 < e.2.1+e.2.2 ∧ e.1<5)
def earlyDouble := omitted.filter fun e => decide (e.2.1=e.2.2)
def earlyUnequal := omitted.filter fun e => decide (e.2.1≠e.2.2)
def later (e : Placement) : Placement := (e.1+1,e.2)

theorem omitted_iff {e : Placement} :
    e∈omitted ↔ e∈placements ∧ e∉extras := by
  obtain ⟨j,a,b⟩ := e
  rw [omitted,List.mem_filter,decide_eq_true_eq,placements_iff,extras_iff]
  constructor
  · rintro ⟨h,lt,hl⟩
    exact ⟨h,fun bad => bad.low.elim lt.not_ge hl.ne⟩
  · rintro ⟨h,hn⟩
    exact ⟨h,lt_of_not_ge (fun le => hn ⟨h,.inl le⟩),
      lt_of_le_of_ne h.pos (fun eq => hn ⟨h,.inr eq⟩)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem placement_counts :
    (List.range 6).map (fun j => (placements.filter fun e => decide (e.1=j)).length)
      = [3,6,10,15,21,28] ∧
    (List.range 6).map (fun j => (extras.filter fun e => decide (e.1=j)).length)
      = [2,4,7,11,16,28] ∧
    placements.Nodup ∧ earlyDouble.length=5 ∧ earlyUnequal.length=10 ∧
    (placements.map record).dedup.length=78 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem collision_types :
    (∀ e ∈ earlyDouble, e.2=(2^e.1,2^e.1) ∧ later e ∈ extras ∧
      record e = record (later e)) ∧
    (∀ e ∈ earlyUnequal, e.2.2=2^e.1 ∧ record e ∈ strictRows ∧ record e ∉ mainLabels) ∧
    (earlyUnequal.map record).Nodup := by decide +kernel

theorem absorbed {e : Placement} (hp : e∈placements) (hn : e∉extras) :
    (e.2.1=e.2.2 ∧ e.2=(2^e.1,2^e.1) ∧ later e∈extras ∧ record e=record (later e)) ∨
    (e.2.1≠e.2.2 ∧ e.2.2=2^e.1 ∧ record e∈catalogue ∧ record e∉mainLabels) := by
  have he := omitted_iff.mpr ⟨hp,hn⟩
  by_cases eq : e.2.1=e.2.2
  · exact .inl ⟨eq,collision_types.1 e (List.mem_filter.mpr ⟨he,decide_eq_true eq⟩)⟩
  rw [← strictRows_eq]
  exact .inr ⟨eq,collision_types.2.1 e (List.mem_filter.mpr ⟨he,decide_eq_true eq⟩)⟩

end
end MultiplicationBudget.Histories.Index
