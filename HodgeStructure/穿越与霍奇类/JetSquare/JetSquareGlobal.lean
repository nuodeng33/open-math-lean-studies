import JetSquareJet

namespace JetSquare

theorem remove_constant (a b m : ℕ) (h : ∀ j : ℕ, 0 < j → a*j ≤ b*j + m) : a ≤ b := by
  specialize h (m+1) (by omega)
  by_contra! hn
  nlinarith

theorem intersection (k v e : ℕ)
    (h : ∀ j : ℕ, 0 < j → staircase v ((k+v+1)*j) ≤ e*j) :
    v*(k+v+1) ≤ e := by
  apply remove_constant _ _ (v^2)
  intro j hj
  have hv : v ≤ (k+v+1)*j := by nlinarith
  have eq := count _ _ hv
  specialize h j hj
  nlinarith

theorem degree_bound (d E A e : ℕ) (he : 0 < E) (ha : A ≤ d*E)
    (h : e*E ≤ A^2) : e ≤ d^2*E := by
  apply (Nat.mul_le_mul_right_iff he).mp
  calc
    e*E ≤ A^2 := h
    _ ≤ (d*E)^2 := Nat.pow_le_pow_left ha 2
    _ = d^2*E*E := by ring

end JetSquare
