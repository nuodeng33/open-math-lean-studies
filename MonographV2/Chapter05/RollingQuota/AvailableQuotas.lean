import SourceCapacity

/-! The indexing in this file starts with preparation 1, as in the
rolling-pools theorem. The choices themselves remain fully adaptive. -/
namespace MultiplicationBudget.SourceCapacity
open Finset

variable {k D M : ℕ} {G : ℕ → Finset ℕ} {q : ℕ → ℕ} {S : Finset ℕ}

theorem select_fresh (rank : Threshold D S M) (past : Finset ℕ)
    (room : past.card + k + D ≤ S.card) :
    ∃ A : Finset ℕ, A.card = k ∧ A ⊆ usable S M ∧ Disjoint past A := by
  obtain ⟨pos,few,many⟩ := rank
  have rank' : Threshold D (insert 0 S) M := by
    refine ⟨pos,?_,?_⟩
    · simpa only [filter_insert, Nat.not_lt_zero, ite_false] using few
    · simpa only [filter_insert, not_le.mpr pos, ite_false] using many
  have size := usable_card (mem_insert_self 0 S) rank'
  have eq : usable (insert 0 S) M = usable S M := by simp [usable,filter_insert]
  rw [eq] at size
  have bigger := card_le_card (subset_insert 0 S)
  have loss : (usable S M).card ≤ (usable S M \ past).card + past.card :=
    card_le_card_sdiff_add_card
  obtain ⟨A,inc,eq⟩ := exists_subset_card_eq (show k ≤ (usable S M \ past).card by omega)
  exact ⟨A,eq,fun _ h => (mem_sdiff.mp (inc h)).1,
    disjoint_left.mpr (fun _ old ha => (mem_sdiff.mp (inc ha)).2 old)⟩

def spent (G : ℕ → Finset ℕ) (k : ℕ) := (Icc 1 k).biUnion G

def total (q : ℕ → ℕ) (k : ℕ) := ∑ i ∈ Icc 1 k, q i

theorem counted (size : ∀ i ∈ Icc 1 k, (G i).card = q i)
    (apart : (↑(Icc 1 k) : Set ℕ).PairwiseDisjoint G) :
    (spent G k).card = total q k := by
  unfold spent total
  rw [card_biUnion apart]
  exact sum_congr rfl size

theorem total_step (q : ℕ → ℕ) (k : ℕ) : total q (k+1) = total q k + q (k+1) := by
  unfold total
  rw [show Icc 1 (k+1) = insert (k+1) (Icc 1 k) by
    ext x; simp only [mem_Icc,mem_insert]; omega,
    sum_insert (by simp),add_comm]

theorem next_quota
    (rank : Threshold D S M) (usedCount : (spent G k).card = total q k)
    (room : total q (k+1) + D ≤ S.card) :
    ∃ A : Finset ℕ, A.card = q (k+1) ∧ A ⊆ S ∧ (∀ z∈A, 0 < z ∧ z ≤ M) ∧
      (∀ i ∈ Icc 1 k, Disjoint (G i) A) ∧ (spent G k ∪ A).card = total q (k+1) := by
  have free : (spent G k).card + q (k+1) + D ≤ S.card := by
    rwa [usedCount,←total_step]
  obtain ⟨A,size,sub,dis⟩ := select_fresh rank _ free
  refine ⟨A,size,fun _ h => (mem_filter.mp (sub h)).1,
    fun _ h => (mem_filter.mp (sub h)).2,?_,?_⟩
  · intro i hi
    exact disjoint_left.mpr (fun _ h h' =>
      disjoint_left.mp dis (mem_biUnion.mpr ⟨i,hi,h⟩) h')
  · rw [card_union_of_disjoint dis,usedCount,size,total_step]


theorem total_reindex (q : ℕ → ℕ) (k : ℕ) :
    total q k = ∑ i ∈ range k, q (i+1) := by
  induction k with
  | zero => simp [total]
  | succ k ih => rw [total_step,ih,sum_range_succ]

theorem counts_of_example {g : ℕ} {sets G : ℕ → Finset ℕ} {M : ℕ → ℕ}
    (q : ℕ → ℕ) (nested : ∀ i j, i<j → j<g → sets i ⊆ sets j)
    (zero : ∀ i<g, 0 ∈ sets i) (rank : ∀ i<g, Threshold D (sets i) (M i))
    (pref : Prefix sets M (fun i => q (i+1)) G g) :
    (∀ k<g, total q (k+1) + D ≤ (sets k).card) ∧
    (used G g).card = total q g := by
  constructor
  · intro k hk
    rw [total_reindex]
    exact (source_counts_iff (quota:=fun i => q (i+1)) nested zero rank).mp ⟨G,pref⟩ k hk
  · rw [total_reindex]
    exact used_card pref

#print axioms counts_of_example

#print axioms select_fresh
#print axioms next_quota
end MultiplicationBudget.SourceCapacity
