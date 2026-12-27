module

public import LogRank.Basic

/-! Turning hereditary density into a cover, with integer accounting. -/

@[expose] public section
set_option autoImplicit false

namespace LogRank
variable {X : Type} {P : Finset X → Prop} {K : ℕ}

def Extracts (P : Finset X → Prop) (K : ℕ) : Prop :=
  ∀ s : Finset X, ∃ t ⊆ s, s.card ≤ K * t.card ∧ P t

def Library (P : Finset X → Prop) (s : Finset X) (k : ℕ) : Prop :=
  ∃ F : Finset (Finset X), F.card ≤ k ∧ (∀ t ∈ F, P t) ∧
    ∀ x ∈ s, ∃ t ∈ F, x ∈ t

/-- After i extractions at least the fraction i/(K+i) has been hit. -/
private theorem batch (h : Extracts P K) (s : Finset X) (i : ℕ) :
    ∃ (F : Finset (Finset X)) (u : Finset X),
      F.card ≤ i ∧ (∀ t ∈ F, P t) ∧ (K+i) * u.card ≤ K * s.card ∧
      ∀ x ∈ s, x ∈ u ∨ ∃ t ∈ F, x ∈ t := by
  classical
  induction i with
  | zero => exact ⟨∅, s, by simp, by simp, by simp, fun _ hx => Or.inl hx⟩
  | succ i ih =>
    obtain ⟨F, u, hf, hp, hu, hc⟩ := ih
    obtain ⟨t, ht, hd, hg⟩ := h u
    let v := u \ t
    have hv : v.card + t.card = u.card := Finset.card_sdiff_add_card_eq_card ht
    have he : v.card ≤ u.card := by omega
    have hK : K * v.card + K * t.card = K * u.card := by rw [← Nat.mul_add, hv]
    refine ⟨insert t F, v, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hf),
      ?_, ?_, fun x hx => ?_⟩
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hf'
      · exact hg
      · exact hp w hf'
    · have := Nat.mul_le_mul_left i he
      rw [← Nat.add_assoc, Nat.add_mul, Nat.add_mul, one_mul]
      rw [Nat.add_mul] at hu
      omega
    · rcases hc x hx with hu' | ⟨w, hw, hxw⟩
      · by_cases hxt : x ∈ t
        · exact Or.inr ⟨t, Finset.mem_insert_self .., hxt⟩
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨hu',hxt⟩)
      · exact Or.inr ⟨w, Finset.mem_insert_of_mem hw, hxw⟩

/-- K extractions at each binary scale suffice. -/
theorem Extracts.library (h : Extracts P K) (hk : 0 < K)
    {s : Finset X} {t : ℕ} (hs : s.card < 2 ^ t) : Library P s (K * t) := by
  classical
  induction t generalizing s with
  | zero =>
    have he : s = ∅ := Finset.card_eq_zero.mp (by simpa using hs)
    exact ⟨∅, by simp, by simp, by simp [he]⟩
  | succ t ih =>
    obtain ⟨F, u, hf, hp, hu, hc⟩ := batch h s K
    have hhalf : 2 * u.card ≤ s.card := by
      rw [← two_mul, mul_comm 2 K, mul_assoc] at hu
      exact Nat.le_of_mul_le_mul_left hu hk
    rw [pow_succ] at hs
    obtain ⟨G, hg, hq, hcg⟩ := ih (s := u) (by omega)
    refine ⟨G ∪ F, ?_, fun a ha => ?_, fun x hx => ?_⟩
    · rw [Nat.mul_succ]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add hg hf)
    · exact (Finset.mem_union.mp ha).elim (hq a) (hp a)
    · rcases hc x hx with hx' | ⟨a, ha, hh⟩
      · obtain ⟨a, ha, hh⟩ := hcg x hx'
        exact ⟨a, Finset.mem_union_left _ ha, hh⟩
      · exact ⟨a, Finset.mem_union_right _ ha, hh⟩

end LogRank
