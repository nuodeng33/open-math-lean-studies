import KSFinalRjCap
import TurnBook

namespace KSFinal
noncomputable section
namespace RamifiedEight
open SpectralMenu StructureCompetition SupportChoice RamifiedJet
open scoped Classical

variable {K : Type} [Field K] {E H c j e i : ℕ}

/-- A row proposes one positive ramification. The vertical label must
be absent, and the requested horizontal lift is an actual root in a jet ring. -/
def ok (K : Type) [Field K] (E H c e : ℕ) (i : Fin E) : Prop :=
  0 < e ∧ (t K c ^ e) ^ H ≠ 0 ∧ ∃ z : Jet K c, z ^ (i.val+1) = t K c ^ e

def Slots (E H j c : ℕ) : Prop :=
  ∃ f : Fin j → ℕ, (∀ i, 0 < f i ∧ f i * H ≤ c) ∧
    ∀ a, 0 < a → a ≤ E → ∃ i, a ∣ f i

theorem accepted (K : Type) [Field K] (hH : 0 < H) (i : Fin E) :
    ok K E H c e i ↔ 0 < e ∧ e * H ≤ c ∧ i.val+1 ∣ e := by
  rw [ok,← pow_mul, ne_eq, monomial_zero,not_lt]
  by_cases h : e*H ≤ c
  · rw [root_iff K ((Nat.le_mul_of_pos_right e hH).trans h)]
  · simp [h]

theorem closed (K : Type) [Field K] (E H c : ℕ) (i : Fin E) :
    IsClosed {e | ok K E H c e i} := isClosed_discrete _

theorem slots_cover (K : Type) [Field K] (hH : 0 < H) (hj : 0 < j)
    (hs : Slots E H j c) : Covers (ok K E H c) j := by
  obtain ⟨f,hf,hh⟩ := hs
  let j0 : Fin j := ⟨0,hj⟩
  refine ⟨Finset.univ.image f, ⟨f j0,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,
    Finset.card_image_le.trans (by simp),?_⟩
  intro i
  obtain ⟨k,hk⟩ := hh (i.val+1) (Nat.succ_pos _) i.isLt
  exact ⟨f k,Finset.mem_image_of_mem _ (Finset.mem_univ _),
    (accepted K hH i).2 ⟨(hf k).1,(hf k).2,hk⟩⟩

end RamifiedEight
end
end KSFinal
