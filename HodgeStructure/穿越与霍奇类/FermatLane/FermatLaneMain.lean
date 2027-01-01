import FermatLaneLists

namespace FermatLane

theorem class_iff (x y : Word) (hx : Balanced x) (hy : Balanced y) :
    x-y ∈ base ↔ parity x = parity y := by
  constructor
  · intro h
    have e : parity (x-y) = 0 := unmarked_base h
    unfold parity at *
    rw [map_sub] at e
    omega
  · intro h
    have hd := base.sub_mem (subtract_bit hx) (subtract_bit hy)
    rw [h, sub_sub_sub_cancel_right] at hd
    exact hd

/-- The quotient has two classes, each with an explicit representative. -/
theorem two_classes :
    Balanced seed ∧ seed ∉ base ∧ seed + seed ∈ base ∧
    (∀ x : Word, Balanced x ↔ x ∈ enlarged) ∧
    (∀ x y : Word, Balanced x → Balanced y → (x-y ∈ base ↔ parity x = parity y)) :=
  ⟨seed_balanced,seed_nonzero,seed_twice,balanced_iff,class_iff⟩

theorem exact_minimum (xs : List ℕ) (hx : Admissible xs) :
    IsLeast {m : ℕ | pack xs - (m:ℤ) • seed ∈ base} (parity (pack xs)).toNat :=
  minimum (list_balanced hx)

theorem one_case : IsLeast {m : ℕ | seed - (m:ℤ) • seed ∈ base} 1 := by
  have he := minimum seed_balanced
  rw [seed_odd] at he
  exact he

end FermatLane
