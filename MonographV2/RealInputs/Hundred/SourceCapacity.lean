import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

/-! Exact input counts for §5.8. Index zero denotes the first preparation.
Counts are fixed but the identities of earlier and later pivot values need
not be fixed. The extension lemma uses only the current reached set. -/

namespace MultiplicationBudget.SourceCapacity
open Finset
set_option maxHeartbeats 600000

def Threshold (D : ℕ) (S : Finset ℕ) (M : ℕ) : Prop :=
  0 < M ∧ (S.filter (fun a => M < a)).card < D ∧
    D ≤ (S.filter (fun a => M ≤ a)).card

def usable (S : Finset ℕ) (M : ℕ) := S.filter (fun a => 0 < a ∧ a ≤ M)

variable {D M N p : ℕ} {S T U : Finset ℕ}

theorem usable_card (zero : 0 ∈ S) (rank : Threshold D S M) :
    (usable S M).card + D = S.card := by
  let high := S.filter (fun a => M < a)
  let closed := S.filter (fun a => M ≤ a)
  have ht : high.card < D := rank.2.1
  have hc : D ≤ closed.card := rank.2.2
  have incl : closed ⊆ insert M high := by
    intro a ha
    obtain ⟨ha,hm⟩ := mem_filter.mp ha
    exact mem_insert.mpr (hm.eq_or_lt.elim (fun eq => Or.inl eq.symm)
      (fun lt => Or.inr (mem_filter.mpr ⟨ha,lt⟩)))
  have bound := (card_le_card incl).trans (card_insert_le M high)
  have dis : Disjoint (usable S M) high := by
    apply disjoint_left.mpr
    intro a ha hb
    exact (mem_filter.mp hb).2.not_ge (mem_filter.mp ha).2.2
  have nz : 0 ∉ usable S M ∪ high := by simp [usable,high]
  have cover : insert 0 (usable S M ∪ high) = S := by
    ext a
    simp only [mem_insert, mem_union, usable, high, mem_filter]
    by_cases h : a=0
    · subst a; simp [zero]
    have pos : 0<a := Nat.pos_of_ne_zero h
    rcases le_or_gt a M with lo|hi
    · simp [h,pos,lo]
    · simp [h,pos,hi]
  have count := congrArg Finset.card cover
  rw [card_insert_of_notMem nz,card_union_of_disjoint dis] at count
  omega

theorem usable_mono (sub : S ⊆ T)
    (old : Threshold D S M) (now : Threshold D T N) :
    usable S M ⊆ usable T N := by
  have le : M ≤ N := by
    by_contra! h
    have inc : S.filter (fun a => M ≤ a) ⊆ T.filter (fun a => N < a) := by
      intro a ha
      obtain ⟨ha,hle⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨sub ha,h.trans_le hle⟩
    exact now.2.1.not_ge (old.2.2.trans (card_le_card inc))
  intro a ha
  obtain ⟨ha,hp,hb⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨sub ha,hp,hb.trans le⟩

theorem available_iff (zero : 0 ∈ S) (rank : Threshold D S M) (old : U ⊆ usable S M) :
    (∃ A : Finset ℕ, A.card=p ∧ A ⊆ usable S M ∧ Disjoint U A) ↔
      U.card + p + D ≤ S.card := by
  have cap := usable_card zero rank
  constructor
  · rintro ⟨A,rfl,ha,hd⟩
    have b := card_le_card (union_subset old ha)
    rw [card_union_of_disjoint hd] at b
    omega
  intro h
  have size := card_sdiff_add_card_eq_card old
  obtain ⟨A,sub,eq⟩ := exists_subset_card_eq (show p ≤ (usable S M \ U).card by omega)
  exact ⟨A,eq,fun _ h => (mem_sdiff.mp (sub h)).1,
    disjoint_left.mpr (fun _ h₁ h₂ => (mem_sdiff.mp (sub h₂)).2 h₁)⟩

def used (G : ℕ → Finset ℕ) (k : ℕ) := (range k).biUnion G

def Prefix (sets : ℕ → Finset ℕ) (threshold quota : ℕ → ℕ)
    (G : ℕ → Finset ℕ) (k : ℕ) : Prop :=
  ∀ i<k, (G i).card = quota i ∧ G i ⊆ usable (sets i) (threshold i) ∧
    Disjoint (used G i) (G i)

variable {sets G : ℕ → Finset ℕ} {threshold quota : ℕ → ℕ} {k g : ℕ}

theorem used_card (pref : Prefix sets threshold quota G k) :
    (used G k).card = ∑ i ∈ range k, quota i := by
  induction k with
  | zero => simp [used]
  | succ k ih =>
    have prev : Prefix sets threshold quota G k := fun i hi => pref i (by omega)
    have eq : used G (k+1) = used G k ∪ G k := by rw [used,range_add_one,biUnion_insert,union_comm];rfl
    rw [eq,card_union_of_disjoint (pref k (by omega)).2.2,ih prev,
      (pref k (by omega)).1,sum_range_succ]

/-- Every previous legal selection remains eligible at the current prefix. -/
theorem still_usable (pref : Prefix sets threshold quota G k)
    (past : ∀ i<k, sets i ⊆ S) (ranks : ∀ i<k, Threshold D (sets i) (threshold i))
    (rank : Threshold D S M) : used G k ⊆ usable S M := by
  intro a ha
  obtain ⟨i,hi,hit⟩ := mem_biUnion.mp ha
  have h := mem_range.mp hi
  exact usable_mono (past i h) (ranks i h) rank ((pref i h).2.1 hit)

/-- This criterion applies to an adaptive continuation. The new choice
depends only on the reached prefix, with no future sets in the premise. -/
theorem next_choice_iff (pref : Prefix sets threshold quota G k)
    (past : ∀ i<k, sets i ⊆ S) (ranks : ∀ i<k, Threshold D (sets i) (threshold i))
    (zero : 0 ∈ S) (rank : Threshold D S M) :
    (∃ A : Finset ℕ, A.card=quota k ∧ A ⊆ usable S M ∧ Disjoint (used G k) A) ↔
      (∑ i ∈ range (k+1), quota i) + D ≤ S.card := by
  rw [available_iff zero rank (still_usable pref past ranks rank),used_card pref,sum_range_succ]

/-- Exact counts characterize the existence of pairwise disjoint sources
on a nested chain. The constructive direction preserves every legal prefix. -/
theorem source_counts_iff (nested : ∀ i j, i<j → j<g → sets i ⊆ sets j)
    (zero : ∀ i<g, 0 ∈ sets i) (rank : ∀ i<g, Threshold D (sets i) (threshold i)) :
    (∃ G, Prefix sets threshold quota G g) ↔
      ∀ k<g, (∑ i ∈ range (k+1), quota i) + D ≤ (sets k).card := by
  constructor
  · rintro ⟨G,pref⟩ k hk
    have prev : Prefix sets threshold quota G k := fun i hi => pref i (hi.trans hk)
    exact (next_choice_iff prev (fun i hi => nested i k hi hk)
      (fun i hi => rank i (hi.trans hk)) (zero k hk) (rank k hk)).mp ⟨G k,pref k hk⟩
  intro counts
  suffices build : ∀ k≤g, ∃ G, Prefix sets threshold quota G k from build g le_rfl
  intro k
  induction k with
  | zero => exact fun _ => ⟨fun _ => ∅,fun _ h => False.elim (by omega)⟩
  | succ k ih =>
    intro hk
    obtain ⟨G,pref⟩ := ih (by omega)
    obtain ⟨A,hA⟩ := (next_choice_iff pref (fun i hi => nested i k hi hk)
      (fun i hi => rank i (hi.trans hk)) (zero k hk) (rank k hk)).mpr (counts k hk)
    let H := Function.update G k A
    have unchanged (i : ℕ) (hi : i < k) : H i = G i := by simp [H,hi.ne]
    have unchangedSet (i : ℕ) (hi : i ≤ k) : used H i = used G i := by
      exact biUnion_congr rfl (fun j hj => unchanged j ((mem_range.mp hj).trans_le hi))
    refine ⟨H,?_⟩
    intro i hi
    rw [unchangedSet i (by omega)]
    rcases Nat.lt_or_eq_of_le (show i≤k by omega) with lt|rfl
    · rw [unchanged i lt]
      exact pref i lt
    · simpa only [H,Function.update_self] using hA

#print axioms usable_card
#print axioms next_choice_iff
#print axioms source_counts_iff
end MultiplicationBudget.SourceCapacity
