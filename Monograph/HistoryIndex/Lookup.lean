module

public import HistoryIndex.Collision
public import HistoryIndex.Cost

/-! History lookup and its exact semantic specification. -/

@[expose] public section

namespace MultiplicationBudget.Histories.Index
open Polynomial MultiplicationBudget.Normal Symbolic
noncomputable section

def fullTable : List (History × ℕ) :=
  (doubles 1 5,25) :: (table ++ extras.map fun e => (record e,fee e.1 e.2.1 e.2.2))

/-- Returns a proved parameter bound. Absence means that the requested
history is impossible for an exact-degree output under the six-step cap. -/
def query (h : History) : Option ℕ := fullTable.lookup h

variable {j a b k : ℕ} {h : History}

theorem fullTable_keys : fullTable.map Prod.fst=index := by
  simp only [fullTable,index,strictRows,List.map_cons,List.map_append,List.map_map]
  rfl

private theorem lookup_iff (l : List (History × ℕ)) (nd : (l.map Prod.fst).Nodup) :
    l.lookup h=some k ↔ (h,k)∈l := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rcases p with ⟨g,j⟩
    rw [List.map_cons,List.nodup_cons] at nd
    by_cases he : h=g
    · subst g
      have notin : (h,k)∉l := fun mem => nd.1 (List.mem_map.mpr ⟨_,mem,rfl⟩)
      simp [notin,eq_comm]
    have hb : (h == g) = false := by simpa using he
    simp [List.lookup_cons,hb,he,ih nd.2]

theorem query_iff : query h=some k ↔ (h,k) ∈ fullTable :=
  lookup_iff _ (fullTable_keys.symm ▸ index_nodup)

theorem query_present :
    (∃ k, query h=some k) ↔ h.length ≤ 6 ∧ (programImage h).Nonempty := by
  rw [←index_program_iff,←fullTable_keys,List.mem_map]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨_,query_iff.mp hk,rfl⟩
  · rintro ⟨⟨g,k⟩,hm,he⟩
    change g=h at he
    subst g
    exact ⟨k,query_iff.mpr hm⟩

theorem query_absent :
    query h=none ↔ 6 < h.length ∨ programImage h=∅ := by
  rw [← not_iff_not,not_or,not_lt]
  change _ ↔ h.length ≤ 6 ∧ programImage h≠∅
  rw [Set.ne_empty_iff_nonempty,← query_present]
  cases query h <;> simp

theorem query_cover (q : query h=some k) : Covered k (Tagged h) := by
  have mem := query_iff.mp q
  rw [fullTable,List.mem_cons,List.mem_append,List.mem_map] at mem
  rcases mem with eq|st|⟨⟨j,a,b⟩,fit,eq⟩
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact five_bound.mono (fun _ hp => hp.1)
  · exact strict_parameters st
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact extra_bound (extras_iff.mp fit)

def prices := [25,28,30,31,32,33]
def distribution := prices.map fun k => (fullTable.filter fun r => decide (r.2=k)).length

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
theorem price_check :
    distribution=[39,10,10,10,17,3] ∧
    (∀ r ∈ fullTable, r.2 ∈ prices) ∧
    (fullTable.filter (fun r => decide (r.2=33))).map Prod.fst=mainLabels := by decide +kernel

end
end MultiplicationBudget.Histories.Index
