import JetCostSquare

namespace JetCost

def depth (p : ℕ) : ℕ := if p = 2 then 5 else if p = 3 then 4 else 3

theorem depth_at_least_three (p : ℕ) : 3 ≤ depth p := by
  unfold depth
  split_ifs <;> omega

theorem fits (p : ℕ) (hp : 2 ≤ p) : 2 * p + 1 ≤ depth p * (p-1) := by
  unfold depth
  split_ifs <;> omega

theorem too_thin (p m : ℕ) (hp : 2 ≤ p) (hm : m < depth p) :
    m * (p-1) < 2 * p + 1 := by
  have h := Nat.mul_le_mul_right (p-1) (show m ≤ depth p - 1 by omega)
  unfold depth at h
  split_ifs at h <;> omega

theorem depth_iff (p m : ℕ) (hp : 2 ≤ p) :
    depth p ≤ m ↔ 2*p+1 ≤ m*(p-1) := by
  constructor
  · exact fun h => (fits p hp).trans (Nat.mul_le_mul_right _ h)
  · intro h
    by_contra hn
    exact Nat.not_lt_of_ge h (too_thin p m hp (Nat.lt_of_not_ge hn))

theorem two_orders (p m : ℕ) (hp : 2 ≤ p) (hm : depth p ≤ m) :
    2*p+2 ≤ m*p ∧ 2*p+1 ≤ m*(p-1) := by
  have e := (depth_iff p m hp).mp hm
  have f := (depth_at_least_three p).trans hm
  rw [Nat.mul_sub,Nat.mul_one] at e
  rw [Nat.mul_sub,Nat.mul_one]
  omega

theorem intermediate (p m j : ℕ) (hm : 2 ≤ m) (hj : j < p) :
    p+1-j ≤ m*(p-j) := by
  have h := Nat.mul_le_mul_right (p-j) hm
  omega

theorem low_vanishing (p q j : ℕ) (hj : 2 ≤ j) (hq : 2*p ≤ q) :
    2*p+1 < j+q := by omega

theorem curve_bounds (p m : ℕ) (hp : 2 ≤ p) (hm : depth p ≤ m) :
    (2*p+2 ≤ m*p ∧ 2*p+1 ≤ m*(p-1)) ∧
    (∀ j, j < p → p+1-j ≤ m*(p-j)) ∧
    (∀ q j, 2 ≤ j → 2*p ≤ q → 2*p+1 < j+q) :=
  ⟨two_orders p m hp hm,fun j => intermediate p m j
    (by have := depth_at_least_three p; omega), low_vanishing p⟩

end JetCost
