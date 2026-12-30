import HalfDeckComplement

namespace HalfDeck

def row (m : ℕ) (u : ℕ) (val : ℕ → ℕ) (c : ℕ) (j : ℕ) :=
  if j < u then val j else if j < u+c then m else 0

variable {m u l : ℕ} {z : ℤ}

theorem room (a : -(l:ℤ) ≤ z) (b : z+2*u ≤ l) (c : (z-l)%2=0) :
    ∃ t : ℕ, u+t ≤ l ∧ 2*(t:ℤ)-l=z := by
  refine ⟨((z+l)/2).toNat,?_⟩
  omega

theorem layout (hm : 0<m) (val : ℕ → ℕ) (h : ∀ j < u, 0 < val j ∧ val j < m)
    (a : -(l:ℤ) ≤ z) (b : z+2*u ≤ l) (c : (z-l)%2=0) :
    ∃ f : Fin l → ℕ, (∀ j, f j ≤ m) ∧
      (∀ j : Fin l, j.val < u → f j = val j.val) ∧
      (∀ j : Fin l, u ≤ j.val → f j = 0 ∨ f j = m) ∧
      (∃ t : ℕ, u+t ≤ l ∧ 2*(t:ℤ)-l=z ∧
        ∀ j : Fin l, f j = m ↔ u ≤ j.val ∧ j.val < u+t) := by
  obtain ⟨t,bnd,k⟩ := room a b c
  refine ⟨fun j => row m u val t j.val, ?_, ?_, ?_, t,bnd,k,?_⟩
  · intro j
    dsimp only [row]
    split
    · exact (h _ ‹_›).2.le
    · split <;> omega
  · intro j jh
    exact ite_eq_left jh
  · intro j jh
    dsimp only [row]
    split_ifs <;> omega
  · intro j
    dsimp only [row]
    split
    · have e := h j.val ‹_›
      omega
    · split <;> omega

variable {d : ℕ}

theorem array (hm : 0<m) (u : Fin d → ℕ) (v : Fin d → ℕ → ℕ)
    (h : ∀ i, ∀ j < u i, 0 < v i j ∧ v i j < m) (z : Fin d → ℤ)
    (good : ∀ i, -(l:ℤ) ≤ z i ∧ z i + 2*u i ≤ l ∧ (z i-l)%2=0) :
    ∃ f : Fin l → Fin d → ℕ, (∀ j i, f j i ≤ m) ∧
      (∀ i, ∀ j : Fin l, j.val < u i → f j i = v i j.val) ∧
      (∀ i, ∀ j : Fin l, u i ≤ j.val → f j i = 0 ∨ f j i = m) ∧
      (∀ i, ∃ t : ℕ, u i+t ≤ l ∧ 2*(t:ℤ)-l=z i ∧
        ∀ j : Fin l, f j i = m ↔ u i ≤ j.val ∧ j.val < u i+t) := by
  choose f a b c e using fun i =>
    layout hm (v i) (h i) (good i).1 (good i).2.1 (good i).2.2
  exact ⟨fun j i => f i j,fun j i => a i j,b,c,e⟩

end HalfDeck
