import HurwitzCase
namespace Hurwitz

theorem sizes {p q : ℕ} (qpos : 0 < q) (pq : q ≤ p)
    (h : p*q + (p+q)%2 ≤ 2*q+7) :
    (q=1 ∧ p≤9) ∨ (q=2 ∧ p≤5) ∨ (q=3 ∧ p≤4) := by
  have l : q < 4 := by
    by_contra! ne
    have r : 4*q ≤ p*q := Nat.mul_le_mul_right q (by omega)
    omega
  rcases (by omega : q = 1 ∨ q = 2 ∨ q = 3) with rfl | rfl | rfl <;> omega

theorem full {s : List Entry} {p q f : ℕ} (hs : ∀ x ∈ s, legal x)
    (ht : 2 ≤ imag s)
    (rank : p + q + 16 = moved s + 2*f)
    (sig : gap s = (p : ℤ) - q) (dim : p*q + 3 ≤ s.length)
    (qpos : 0 < q) (pq : q ≤ p) :
    (q=1 ∧ p≤9) ∨ (q=2 ∧ p≤5) ∨ (q=3 ∧ p≤4) := by
  have e := period hs ht rank sig dim
  exact sizes qpos pq (by omega)

theorem no_sixteen {s : List Entry} {f : ℕ} (hs : ∀ x ∈ s, legal x)
    (ht : 2 ≤ imag s)
    (rank : 24 = moved s + 2*f)
    (sig : gap s = 0) (dim : 16 + 3 ≤ s.length) : False := by
  have e := classify hs ht rank sig (by omega)
  omega

end Hurwitz
