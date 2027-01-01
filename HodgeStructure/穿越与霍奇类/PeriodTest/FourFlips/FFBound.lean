import FFChoice

namespace FourFlips

def reachable (B : Finset Slot) (s t : State) (m : ℕ) : Prop :=
  ∃ A : Finset Slot, A.card ≤ m ∧ (∀ i ∈ A, i ∉ B) ∧ (∀ i ∉ A, s i = t i)

theorem stay (B : Finset Slot) (s : State) (m : ℕ) : reachable B s s m := by
  exact ⟨∅,by simp,by simp,by simp⟩

theorem move {B : Finset Slot} {i : Slot} {s t : State} {m n : ℕ} (hi : i ∉ B)
    (hs : reachable B (flip s i) t m) (hm : m < n) : reachable B s t n := by
  obtain ⟨A,hA,hB,he⟩ := hs
  refine ⟨insert i A,?_,?_,?_⟩
  · exact le_trans (Finset.card_insert_le i A) (by omega)
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hi
    · exact hB j hj
  · intro j hj
    have hn : j ≠ i ∧ j ∉ A := by simpa only [Finset.mem_insert,not_or] using hj
    simpa only [flip,ite_eq_right hn.1] using he j hn.2

variable (K : Type) [Field K]

theorem terminate (k : State → ℕ) (h₁ : ∀ s, 1 ≤ k s)
    (h₂ : ∀ s, 2 ≤ k s → ordinary k s ∨ exceptional K k s)
    (B : Finset Slot) (hB : B.card ≤ 6) (n : ℕ) (s : State) (hn : k s ≤ n) :
    ∃ t, k t = 1 ∧ reachable B s t n := by
  induction n generalizing s with
  | zero => have := h₁ s; omega
  | succ n ih =>
    have := h₁ s
    by_cases h : k s = 1
    · exact ⟨s,h,stay B s _⟩
    rcases h₂ s (by omega) with hs | hs
    · obtain ⟨i,hi,hk⟩ := drop hB hs
      obtain ⟨t,ht,hr⟩ := ih (flip s i) (by omega)
      exact ⟨t,ht,move hi hr (by omega)⟩
    · obtain ⟨i,hi,hk⟩ := escape K hB hs
      rcases hk with hk | ⟨hk,hp⟩
      · have := h₁ (flip s i)
        exact ⟨flip s i,by omega,move hi (stay B _ 0) (by omega)⟩
      · obtain ⟨j,hj,hj'⟩ := drop hB hp
        have := h₁ (flip (flip s i) j)
        exact ⟨flip (flip s i) j,by omega,move hi (move hj (stay B _ 0)
          (show 0 < 1 by decide)) (by omega)⟩

theorem main (k : State → ℕ) (hk : ∀ s, 1 ≤ k s ∧ k s ≤ 4)
    (hp : ∀ s, 2 ≤ k s → ordinary k s ∨ exceptional K k s)
    (B : Finset Slot) (hB : B.card ≤ 6) (s : State) :
    ∃ t, k t = 1 ∧ reachable B s t 4 ∧ ∀ i ∈ B, s i = t i := by
  obtain ⟨t,ht,hr⟩ := terminate K k (fun u ↦ (hk u).1) hp B hB 4 s (hk s).2
  refine ⟨t,ht,hr,?_⟩
  obtain ⟨A,-,hA,he⟩ := hr
  exact fun i hi ↦ he i (fun ha ↦ hA i ha hi)

end FourFlips