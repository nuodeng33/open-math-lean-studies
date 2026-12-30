import KSFinalRcLabels

namespace KSFinal
namespace RealCode

open RealPairs

variable {ι : Type*} [Fintype ι]

def PairwiseFull (C : Finset (Choice ι)) : Prop :=
  (∀ i t, ∃ s ∈ C, s i = t) ∧
  (∀ i j, i ≠ j → ∀ p q, ∃ s ∈ C, s i = p ∧ s j = q)

def Letter (C : Finset (Choice ι)) (u v : Counts ι) : Prop :=
  ∀ s ∈ C, gain u v s ≤ 1

theorem single_place {C : Finset (Choice ι)} (full : PairwiseFull C) {u v : Counts ι}
    (h : Letter C u v) (i : ι) : max (u i) (v i) ≤ 1 := by
  obtain ⟨s, hs, hi⟩ := full.1 i (best (u i) (v i))
  have hh : pick (s i) (u i) (v i) ≤ gain u v s :=
    Finset.single_le_sum (f := fun k => pick (s k) (u k) (v k))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [hi, pick_best] at hh
  exact hh.trans (h _ hs)

theorem two_places {C : Finset (Choice ι)} (full : PairwiseFull C) {u v : Counts ι}
    (h : Letter C u v) (i j : ι) (ne : i ≠ j) :
    max (u i) (v i) + max (u j) (v j) ≤ 1 := by
  classical
  obtain ⟨s, hs, hi, hj⟩ := full.2 i j ne (best (u i) (v i)) (best (u j) (v j))
  calc
    _ = ∑ t ∈ ({i,j} : Finset ι), pick (s t) (u t) (v t) := by
        simp [ne, hi, hj, pick_best]
    _ ≤ gain u v s := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ 1 := h _ hs

theorem one_letter {C : Finset (Choice ι)} (full : PairwiseFull C) {u v : Counts ι}
    (h : Letter C u v) : score u v ≤ 1 := by
  classical
  by_cases some : ∃ i, 0 < max (u i) (v i)
  · obtain ⟨i,hi⟩ := some
    have others : ∀ j, j ∈ (Finset.univ : Finset ι) → j ≠ i → max (u j) (v j) = 0 := by
      intro j _ ne
      have p := two_places full h j i ne
      omega
    unfold score
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) others]
    exact single_place full h i
  push Not at some
  unfold score
  rw [Finset.sum_eq_zero (fun i _ => Nat.eq_zero_of_le_zero (some i))]
  exact Nat.zero_le _

theorem arbitrary_source {C : Finset (Choice ι)} (full : PairwiseFull C)
    (u v : Counts ι) {κ : Type*} [Fintype κ] (a b : κ → Counts ι)
    (legal : ∀ t, Letter C (a t) (b t))
    (pu : ∀ i, u i ≤ ∑ t, a t i) (pv : ∀ i, v i ≤ ∑ t, b t i) :
    score u v ≤ Fintype.card κ := by
  calc
    _ ≤ ∑ i, ∑ t, max (a t i) (b t i) := by
      apply Finset.sum_le_sum
      intro i _
      exact max_le ((pu i).trans (Finset.sum_le_sum fun _ _ => le_max_left _ _))
        ((pv i).trans (Finset.sum_le_sum fun _ _ => le_max_right _ _))
    _ = ∑ t, score (a t) (b t) := Finset.sum_comm
    _ ≤ ∑ _ : κ, 1 := Finset.sum_le_sum fun t _ => one_letter full (legal t)
    _ = _ := by simp

end RealCode
end KSFinal
