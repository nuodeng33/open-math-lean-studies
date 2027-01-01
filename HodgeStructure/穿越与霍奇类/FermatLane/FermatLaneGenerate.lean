import FermatLaneSmall

namespace FermatLane

variable {A : Type*} [AddCommGroup A]

variable {v : ℕ → A} (h : Laws v)
include h

theorem close_even (ha : alpha v = 0) (z : ∀ i : Fin 20, v (col i) = 0)
    (a : ℕ) (hl : a < 55) (he : a % 2 = 0) : v a = 0 := by
  by_cases hb : 16 ≤ a
  · let i : Fin 20 := ⟨(a-16)/2, by omega⟩
    have e : col i = a := by unfold col i; simp only; omega
    exact e ▸ z i
  obtain ⟨h2,h4,h6,h8,h10,h12,h14⟩ := close_low h ha z
  have hh : a = 0 ∨ a = 2 ∨ a = 4 ∨ a = 6 ∨ a = 8 ∨ a = 10 ∨
      a = 12 ∨ a = 14 := by omega
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | assumption | exact h.zero

theorem close_half (ha : alpha v = 0) (z : ∀ i : Fin 20, v (col i) = 0)
    (a : ℕ) (hl : a < 55) : v a = 0 := by
  by_cases he : a%2 = 0
  · exact close_even h ha z a hl he
  rw [odd_shift h (by omega) hl, close_even h ha z (55-a) (by omega) (by omega), add_zero]
  by_cases hc : 2*a < 55
  · exact close_even h ha z _ hc (by omega)
  rw [mirror h (j:=110-2*a) (k:=2*a) (by omega) (by omega) (by omega),
      close_even h ha z (110-2*a) (by omega) (by omega), neg_zero]

theorem determine (ha : alpha v = 0) (z : ∀ i : Fin 20, v (col i) = 0)
    (a : ℕ) (hl : a < 110) : v a = 0 := by
  by_cases ht : a < 55
  · exact close_half h ha z _ ht
  by_cases he : a = 55
  · rw [he]; exact h.half
  rw [mirror h (j:=110-a) (k:=a) (by omega) (by omega) (by omega),
      close_half h ha z (110-a) (by omega), neg_zero]

end FermatLane
