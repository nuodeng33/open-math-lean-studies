import FFMinor

namespace FourFlips

abbrev Slot := Fin 21
abbrev State := Slot → Bool

def flip (s : State) (i : Slot) : State :=
  fun j ↦ if j = i then !(s i) else s j

def ordinary (k : State → ℕ) (s : State) : Prop :=
  ∃ a b : Finset Slot, 16 ≤ a.card ∧ b.card ≤ 9 ∧
    ∀ i ∈ a, i ∉ b → k (flip s i) < k s

theorem drop {B : Finset Slot} (hB : B.card ≤ 6) {k : State → ℕ} {s : State}
    (h : ordinary k s) : ∃ i ∉ B, k (flip s i) < k s := by
  obtain ⟨a,b,ha,hb,t⟩ := h
  have hc : (b ∪ B).card < a.card :=
    lt_of_le_of_lt (Finset.card_union_le _ _) (by omega)
  obtain ⟨i,hi,hu⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  have hn : i ∉ b ∧ i ∉ B := by simpa only [Finset.mem_union,not_or] using hu
  exact ⟨i,hn.2,t i hi hn.1⟩

variable (K : Type) [Field K]

def exceptional (k : State → ℕ) (s : State) : Prop :=
  k s = 2 ∧ ∃ (A : Finset Slot) (u : Slot → K) (v : Fin 3 → K)
      (p : Slot → Fin 3 → K) (q : Slot → Slot → K),
    14 ≤ A.card ∧
    (∃ a, v a ≠ 0) ∧
    (∀ i ∈ A, ∀ j ∈ A, line (p i) (p j) → i = j) ∧
    (∀ S : Finset Slot, S ⊆ A → 6 ≤ S.card → ∃ i ∈ S, ¬line u (q i)) ∧
    ∀ i ∈ A, k (flip s i) ≤ 2 ∧
      (k (flip s i) = 2 → ¬ ordinary k (flip s i) → flat u (q i) v (p i))

theorem escape {B : Finset Slot} (hB : B.card ≤ 6) {k : State → ℕ} {s : State}
    (h : exceptional K k s) :
    ∃ i ∉ B, k (flip s i) < 2 ∨ (k (flip s i) = 2 ∧ ordinary k (flip s i)) := by
  obtain ⟨-,A,u,v,p,q,hA,hv,hp,hq,hs⟩ := h
  have hc : 7 ≤ (A \ B).card := by
    have hh := Finset.le_card_sdiff B A
    omega
  obtain ⟨i,hi,hg⟩ := exchange hc hv
    (p := p) (q := q) (u := u)
    (fun i h₁ j h₂ ↦ hp i (Finset.mem_sdiff.mp h₁).1 j (Finset.mem_sdiff.mp h₂).1)
    (fun S hS ↦ hq S (Finset.Subset.trans hS Finset.sdiff_subset))
  obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hi
  obtain ⟨he,hf⟩ := hs i ha
  refine ⟨i,hb,?_⟩
  rcases he.eq_or_lt with he | he
  · exact Or.inr ⟨he,by by_contra ho; exact hg (hf he ho)⟩
  · exact Or.inl he

end FourFlips