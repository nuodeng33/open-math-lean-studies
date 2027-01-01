import PcOne

namespace PencilChain

variable {n : ℕ} {A : Fin (n+2) → Type}

def PairKeeps (j : ∀ i, A i) (k : ℕ) (t : ∀ i, A i) :=
  ∀ i : Fin (n+2), i.val = k ∨ i.val = k+1 → t i = j i

theorem pairSelf (j : ∀ i, A i) (k : ℕ) : PairKeeps j k j := by
  intro i _
  rfl

theorem pairLose (j t : ∀ i, A i) (h : t ≠ j) :
    ∃ k ≤ n, ¬ PairKeeps j k t := by
  by_contra z
  apply h
  funext i
  have y : PairKeeps j (i.val-1) t := by
    by_contra w
    exact z ⟨i.val-1,by omega,w⟩
  exact y i (by omega)

end PencilChain
