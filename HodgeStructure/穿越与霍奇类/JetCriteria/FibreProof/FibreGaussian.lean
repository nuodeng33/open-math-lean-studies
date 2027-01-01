import Mathlib.Algebra.Module.LinearMap.Basic

namespace FibreGaussian

variable {E : Type*} [AddCommGroup E]

theorem kernel (i : E →+ E) {T s t : E}
    (ker : ∀ a, a + i a = 0 → a = 0 ∨ a = T)
    (ord : T + T = 0) (a : s + t = T) (b : -s + i t = T) :
    (s = T ∧ t = 0) ∨ (s = 0 ∧ t = T) := by
  have kt : t + i t = 0 := by
    have h : -s + i t = s + t := b.trans a.symm
    have h' : i t = s + (s + t) := by rw [← h, add_neg_cancel_left]
    rw [h', ← add_assoc, add_comm t s, a,ord]
  rcases ker _ kt with h | h
  · exact Or.inl ⟨by simpa [h] using a, h⟩
  · exact Or.inr ⟨by simpa [h] using (add_right_cancel (show s+t=0+t by simpa [h] using a)),h⟩

theorem split (i : E →+ E) (T t : E) (nt : T ≠ 0)
    (ord : T + T = 0) (two : t+t = 0)
    (sq : ∀ a, i (i a) = -a)
    (ker : ∀ a, a + i a = 0 → a = 0 ∨ a = T) :
    (t + i t = 0 ∧ t + i t + T ≠ 0) ∨
    (t + i t ≠ 0 ∧ t + i t + T = 0) := by
  have ht : -t = t := neg_eq_of_add_eq_zero_right two
  have h : t + i t + i (t + i t) = 0 := by
    rw [map_add, sq, ht, add_assoc, ← add_assoc (i t), ←map_add,two,map_zero,
      zero_add,two]
  rcases ker _ h with a | a
  · exact Or.inl ⟨a, by simpa [a] using nt⟩
  · exact Or.inr ⟨by simpa [a] using nt, by simpa [a] using ord⟩

def separates (i : E →+ E) (T t : E) :=
    (t + i t = 0 ∧ t + i t + T ≠ 0) ∨
    (t + i t ≠ 0 ∧ t + i t + T = 0)

theorem allRoots (i : E →+ E) {T s t : E} (nt : T ≠ 0)
    (ord : T + T = 0) (sq : ∀ z, i (i z) = -z)
    (ker : ∀ z, z + i z = 0 → z = 0 ∨ z = T)
    (a : (s+s)+(t+t) = T) (b : -(s+s) + i (t+t) = T) :
    (s+s = T ∧ t+t = 0 ∧ separates i T t) ∨
    (s+s = 0 ∧ t+t = T ∧ separates i T s) := by
  rcases kernel i ker ord a b with ⟨x,y⟩|⟨x,y⟩
  · exact Or.inl ⟨x,y,split i T t nt ord y sq ker⟩
  · exact Or.inr ⟨x,y,split i T s nt ord x sq ker⟩

end FibreGaussian