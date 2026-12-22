module

public import HistoryIndex.Lookup
public import HistoryIndex.Novel

/-! Exactly 89 chronological histories. Every present row has an explicit program and a polynomial parameter bound. -/

@[expose] public section

namespace MultiplicationBudget.Histories.Index
open Polynomial MultiplicationBudget.Normal Symbolic
noncomputable section

variable {k : ℕ} {h : History}

def feasible : Set History := {h | h.length≤6 ∧ (programImage h).Nonempty}

theorem feasible_eq : feasible = ↑index.toFinset := by
  ext h
  rw [Finset.mem_coe,List.mem_toFinset,index_program_iff]
  rfl

theorem feasible_finite : feasible.Finite := by
  rw [feasible_eq]
  exact Finset.finite_toSet _

theorem feasible_card : feasible.ncard=89 := by
  rw [feasible_eq,Set.ncard_coe_finset,List.toFinset_card_of_nodup index_nodup]
  exact counts.2.2.2.2.2.2.1

lemma card_for_length {n : ℕ} (hn : n ≤ 6) :
    {h : History | h.length=n ∧ (programImage h).Nonempty}.ncard =
      (index.filter (fun h => decide (h.length=n))).length := by
  let f := fun h : History => decide (h.length=n)
  have he : {h : History | h.length=n ∧ (programImage h).Nonempty} =
      ↑(index.filter f).toFinset := by
    ext h
    rw [Finset.mem_coe,List.mem_toFinset,List.mem_filter,index_program_iff]
    simp only [Set.mem_ofPred_eq,f,decide_eq_true_eq]
    exact ⟨fun H => ⟨⟨H.1.trans_le hn,H.2⟩,H.1⟩,fun H => ⟨H.2,H.1.2⟩⟩
  rw [he,Set.ncard_coe_finset,List.toFinset_card_of_nodup (index_nodup.filter _)]

theorem five_and_six :
    {h : History | h.length=5 ∧ (programImage h).Nonempty}.ncard=1 ∧
    {h : History | h.length=6 ∧ (programImage h).Nonempty}.ncard=88 := by
  rw [card_for_length (by decide : 5≤6),card_for_length (by decide : 6≤6)]
  exact counts.2.2.2.2.2.2.2

theorem query_main_iff : query h=some 33 ↔ h∈mainLabels := by
  rw [query_iff,←price_check.2.2,List.mem_map]
  constructor
  · intro mem
    exact ⟨(h,33),List.mem_filter.mpr ⟨mem,rfl⟩,rfl⟩
  · rintro ⟨⟨g,n⟩,mem,he⟩
    obtain ⟨hm,hp⟩ := List.mem_filter.mp mem
    have hn : n=33 := of_decide_eq_true hp
    change g=h at he
    subst g n
    exact hm

theorem query_main (q : query h=some k) : k=33 ↔ h ∈ mainLabels := by
  rw [←query_main_iff,q,Option.some.injEq]

theorem query_small (q : query h=some k) (small : k<33) :
    interior (closure (programImage h)) = ∅ := by
  rw [programImage_eq]
  exact (query_cover q).no_interior small

theorem query_obstruction :
    ∃ q : MvPolynomial (Fin 33) ℝ, q≠0 ∧
      ∀ h : History, ∀ k < 33, query h=some k →
        ∀ v ∈ closure (programImage h), MvPolynomial.eval v q=0 := by
  obtain ⟨q,hq,van⟩ := labelled_obstruction
  refine ⟨q,hq,?_⟩
  intro h k lt found
  have len := (query_present.mp ⟨_,found⟩).1
  rw [programImage_eq]
  exact van h len (fun hm => lt.ne ((query_main found).mpr hm))

theorem query_spec (q : query h=some k) :
    (∃ l : Program, history l=h ∧ l.length≤6 ∧ Evaluates l (X^32)) ∧
    Covered k (Tagged h) ∧ k∈prices ∧
    ((interior (programImage h)).Nonempty ↔ k=33) ∧
    (k<33 → interior (closure (programImage h)) = ∅) := by
  have ok := query_present.mp ⟨_,q⟩
  exact ⟨index_witness (index_program_iff.mpr ok),query_cover q,
    price_check.2.1 _ (query_iff.mp q), (program_classification ok.1).1.trans (query_main q).symm,
    query_small q⟩

/-- Two independent flags for an old product and a genuinely new direction. -/
def options (e : Placement) : Bool × Bool :=
  (decide (e.2.1=0 ∨ e.2.1=e.2.2 ∧ e.2.1+e.2.2≤2^e.1), decide (0<e.2.1 ∧ 1<e.2.2))

theorem options_correct {e : Placement} (he : e∈extras) :
    ((options e).1=true ↔ Old e.1 e.2.1 e.2.2) ∧
    ((options e).2=true ↔ NewDirection e.1 e.2.1 e.2.2) := by
  obtain ⟨j,a,b⟩ := e
  have ok := extras_iff.mp he
  rw [old_iff ok.toFits,new_iff ok]
  simp only [options,decide_eq_true_eq,and_self]

def option_count (o : Bool × Bool) := (extras.filter fun e => decide (options e=o)).length

set_option maxRecDepth 20000 in
theorem option_totals :
    option_count (true,false)=32 ∧ option_count (true,true)=10 ∧
    option_count (false,true)=26 ∧ option_count (false,false)=0 := by decide +kernel

end
end MultiplicationBudget.Histories.Index
