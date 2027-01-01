import QuadricReadRow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace QuadricRead

def plusSum (b : List ℤ) : ℕ := (b.map Int.toNat).sum
def minusSum (b : List ℤ) : ℕ := (b.map fun i => (-i).toNat).sum
def energy (b : List ℤ) : ℕ := (b.map fun i => (i.natAbs ^ 2) / 4).sum

theorem sum_signed (b : List ℤ) : b.sum = (plusSum b : ℤ) - (minusSum b : ℤ) := by
  induction b with
  | nil => simp [plusSum,minusSum]
  | cons i b ih =>
    have h : (Int.toNat i : ℤ) - (Int.toNat (-i) : ℤ) = i := by omega
    simp only [plusSum,minusSum,List.map_cons,List.sum_cons,Nat.cast_add] at ih ⊢
    omega

theorem energy_add (b : List ℤ) (i : ℤ) :
    energy (i::b) = i.natAbs^2 / 4 + energy b := by
  simp [energy]

theorem energy_bound (b : List ℤ) :
    4 * energy b ≤ (plusSum b)^2 + (minusSum b)^2 := by
  induction b with
  | nil => simp [energy,plusSum,minusSum]
  | cons i b ih =>
    have h : i.natAbs^2 = (i.toNat)^2 + ((-i).toNat)^2 := by
      rcases le_total i 0 with hi | hi
      · rw [show i.natAbs = (-i).toNat by omega,show i.toNat = 0 by omega,zero_pow (by decide),zero_add]
      · rw [show i.natAbs = i.toNat by omega,show (-i).toNat = 0 by omega,zero_pow (by decide),add_zero]
    have hu := Nat.div_mul_le_self (i.natAbs^2) 4
    rw [energy_add,show plusSum (i::b) = i.toNat + plusSum b by simp [plusSum],
      show minusSum (i::b) = (-i).toNat + minusSum b by simp [minusSum]]
    nlinarith [Nat.zero_le (i.toNat * plusSum b), Nat.zero_le ((-i).toNat * minusSum b)]

theorem balanced_bound {b : List ℤ} (h : b.sum = 0) :
    2 * energy b ≤ (plusSum b)^2 := by
  have h₁ := energy_bound b
  have h₂ := sum_signed b
  rw [show minusSum b = plusSum b by omega] at h₁
  omega

theorem erase_small {i : ℤ} (hi : -1 ≤ i ∧ i ≤ 1) (b : List ℤ) :
    energy (i::b) = energy b := by
  rw [energy_add]
  have h : i.natAbs = 0 ∨ i.natAbs = 1 := by omega
  rcases h with h | h <;> simp [h]

end QuadricRead
