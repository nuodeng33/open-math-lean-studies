import PoleLiftTable

namespace PoleLift

/-- The endpoint of the guaranteed positive weight gap. -/
def orderBound (δ d a : ℕ) := δ / (d-a) + 1

theorem order_last (δ d a : ℕ) (h : a < d) :
    δ < orderBound δ d a * (d-a) := by
  unfold orderBound
  exact (Nat.div_lt_iff_lt_mul (show 0 < d-a by omega)).mp (Nat.lt_succ_self _)

theorem order_min (δ d a k : ℕ) (h : a < d) :
    orderBound δ d a ≤ k ↔ δ < k * (d-a) := by
  unfold orderBound
  exact Nat.div_lt_iff_lt_mul (by omega)

theorem two_layers (δ d a : ℕ) (h : a < d) :
    orderBound δ d a = 1 ↔ δ + a < d := by
  have g := order_min δ d a 1 h
  have k : 0 < orderBound δ d a := Nat.zero_lt_succ _
  rw [one_mul] at g
  omega

theorem threshold (δ d a : ℕ) (h : a < d) (eq : δ+a=d) :
    orderBound δ d a = 2 := by
  have t := order_min δ d a 1 h
  have u := order_min δ d a 2 h
  rw [one_mul] at t
  rw [two_mul] at u
  omega

theorem weight_forces_zero (δ d a k : ℕ) (h : a < d)
    (hk : orderBound δ d a ≤ k) :
    δ + k*a < k*d := by
  have lo := (order_min δ d a k h).mp hk
  rw [Nat.mul_sub] at lo
  omega

theorem truncate_index (δ d a b : ℕ) (ha : a < d) :
    let k := orderBound (δ + b*(d-2)) d a
    δ + b*(d-2) + k*a < k*d :=
  weight_forces_zero _ _ _ _ ha le_rfl

theorem cutoff_full (a b : ℕ) (g : 0 < a) (h : 0 < b) :
    orderBound (a-1) (a+b) a = (a+b-1)/b := by
  unfold orderBound
  have t : a+b-1 = a-1+b := by omega
  rw [t,Nat.add_div_right _ h]
  rw [show a+b-a=b by omega]

end PoleLift
