import KSFinalRjMenu

namespace KSFinal
noncomputable section
namespace RamifiedJet
open PowerSeries

variable {K V : Type*} [Field K] {E H e q D : ℕ}

/-- Disjoint union of one vertical scheme labelled zero and
the power covers of degrees 1,...,E with their degrees as labels. -/
def witness (K : Type*) [Field K] (E H : ℕ) : Test K ℕ E H where
  trueLabels := {a | 0 < a ∧ a ≤ E}
  accepts := fun q u a => (a = 0 ∧ u ^ H = 0) ∨
    (0 < a ∧ a ≤ E ∧ ∃ z : Jet K q, z ^ a = u)
  horizontal := by
    intro a ha
    refine ⟨a,ha.1,ha.2,?_⟩
    rintro _ q _ ⟨b,rfl⟩
    exact Or.inr ⟨ha.1,ha.2,t K q ^ b,by rw [← pow_mul,mul_comm]⟩
  vertical := by
    intro q u a h ha
    rcases h with h | h
    · exact h.2
    · exact (ha ⟨h.1,h.2.1⟩).elim

theorem safe_of_exact {M : Menu}
    (hw : Seen M (witness K E H) = (witness K E H).trueLabels) : Safe M H := by
  intro e q hM
  by_contra! hn
  have hz : (t K q ^ e) ^ H = 0 := by rw [← pow_mul,monomial_zero]; exact hn
  have h0 : 0 ∈ Seen M (witness K E H) := ⟨e,q,hM,Or.inl ⟨rfl,hz⟩⟩
  rw [hw] at h0
  exact (lt_irrefl (0 : ℕ)) h0.1

theorem hits_of_exact {M : Menu} (hH : 0 < H)
    (hw : Seen M (witness K E H) = (witness K E H).trueLabels) : Hits M E := by
  intro a ha he
  have ht : a ∈ Seen M (witness K E H) := by rw [hw]; exact ⟨ha,he⟩
  obtain ⟨e,q,hm,h⟩ := ht
  have hl : e ≤ q := (Nat.le_mul_of_pos_right e hH).trans (safe_of_exact hw _ _ hm)
  rcases h with h | h
  · exact (ha.ne' h.1).elim
  · exact ⟨e,q,hm,(root_iff K hl).1 h.2.2⟩

theorem witness_iff (K : Type*) [Field K] {M : Menu} (hp : Positive M) (E : ℕ)
    (hH : 0 < H) :
    Seen M (witness K E H) = (witness K E H).trueLabels ↔ Hits M E ∧ Safe M H :=
  ⟨fun h => ⟨hits_of_exact hH h,safe_of_exact h⟩,fun h => seen_exact _ hp h.1 h.2⟩

theorem transfer {M : Menu} (hp : Positive M) (hH : 0 < H)
    (hw : Seen M (witness K E H) = (witness K E H).trueLabels)
    (Y : Test K V E H) : Seen M Y = Y.trueLabels :=
  seen_exact Y hp (hits_of_exact hH hw) (safe_of_exact hw)

end RamifiedJet
end
end KSFinal
