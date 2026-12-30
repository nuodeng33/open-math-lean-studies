import CircuitLabels

/-! When two positions receive labels, each position can use a different
omitted label to balance its test. -/

namespace CircuitLabels

open Finset
noncomputable section

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

def weight (m : Row I) (S : Finset I) (q : I → I → R) : R := by
  classical
  exact if Hit m S then ∏ i ∈ S, q i (m.1 i) else 0

def table (a : Row I → R) (S : Finset I) (q : I → I → R) : R :=
  ∑ m, a m * weight m S q

def Centered (S : Finset I) (q : I → I → R) := ∀ i ∈ S, ∑ j, q i j = 0

def Isolates (S : Finset I) (m : Row I) (q : I → I → R) : Prop :=
  ∀ i ∈ S, ∀ j, j = i ∨ j ∉ S → q i j = if m.1 i = j then 1 else 0

omit [Fintype I] in
theorem hit_value {S : Finset I} {m : Row I} {q : I → I → R}
    (h : Hit m S) (hq : Isolates S m q) : weight m S q = 1 := by
  classical
  rw [weight,ite_eq_left h]
  apply prod_eq_one
  intro i hi
  rw [hq _ hi _ (emitted h hi),ite_eq_left rfl]

omit [Fintype I] in
theorem miss_value {S : Finset I} {m t : Row I} {q : I → I → R}
    (h : Hit m S) (ne : t ≠ m) (hq : Isolates S m q) : weight t S q = 0 := by
  classical
  by_cases ht : Hit t S
  · rw [weight,ite_eq_left ht]
    by_contra hn
    apply ne
    apply unique ht h
    intro i hi
    by_contra no
    apply hn
    apply prod_eq_zero hi
    rw [hq _ hi _ (emitted ht hi),ite_eq_right (Ne.symm no)]
  · simp [weight,ht]

theorem isolate {S : Finset I} {m : Row I} {q : I → I → R}
    (h : Hit m S) (hq : Isolates S m q) (a : Row I → R) : table a S q = a m := by
  unfold table
  rw [sum_eq_single m]
  · rw [hit_value h hq,mul_one]
  · intro t _ ne
    rw [miss_value h ne hq,mul_zero]
  · simp

theorem plain {S : Finset I} {m : Row I} (h : Hit m S) (a : Row I → R) :
    ∃ q, table a S q = a m :=
  ⟨fun i j => if m.1 i = j then 1 else 0,isolate h (fun _ _ _ _ => rfl) a⟩

def Away (S : Finset I) := ∀ i ∈ S, ∃ j ∈ S, j ≠ i

theorem centre {S : Finset I} {m : Row I} (h : Hit m S) (hs : Away S)
    (a : Row I → R) : ∃ q, Centered S q ∧ table a S q = a m := by
  classical
  let p (i : I) : I := if hi : i ∈ S then Classical.choose (hs i hi) else i
  have hp (i : I) (hi : i ∈ S) : p i ∈ S ∧ p i ≠ i := by
    simp only [p,dite_eq_left hi]
    exact Classical.choose_spec (hs i hi)
  let q : I → I → R := fun i j =>
    (if m.1 i = j then 1 else 0) - (if p i = j then 1 else 0)
  refine ⟨q,?_,isolate h ?_ a⟩
  · intro i _
    simp [q,sum_sub_distrib]
  · intro i hi j hj
    have ne : p i ≠ j := by
      intro e
      rcases hj with eq|no
      · exact (hp i hi).2 (e.trans eq)
      · exact no (e ▸ (hp i hi).1)
    simp [q,ne]

omit [Fintype I] [DecidableEq I] in
theorem singleton_of_not_away {S : Finset I} (h : ¬Away S) :
    ∃ i, S = {i} := by
  unfold Away at h
  push Not at h
  obtain ⟨i,hi,he⟩ := h
  refine ⟨i,?_⟩
  ext j
  exact ⟨fun hj => mem_singleton.mpr (he j hj),fun hj => (mem_singleton.mp hj).symm ▸ hi⟩

end
end CircuitLabels
