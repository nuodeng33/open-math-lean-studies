import FaceSelectOrbit

namespace FaceSelect

/-- Hilbert-function bound after choosing independent additive and Laurent parameters. -/
def Box (a b m M d : ℕ) : Prop :=
  ∀ j : ℕ, d ≤ j →
    (j + (a+b) + 1).choose (a+b+1) -
      (j - d + (a+b) + 1).choose (a+b+1) ≤
      (m*j+1)^a * (2*M*j+1)^b

def cap (a b m M : ℕ) := (a + b).factorial * (m^a * (2*M)^b)

theorem edge_bound {m : ℕ} (hm : 1 ≤ m) (k d a : ℕ) :
    (m * (k + d) + 1)^a ≤ m^a * (k + 1 + d)^a := by
  rw [← mul_pow]
  apply Nat.pow_le_pow_left
  rw [show k + 1 + d = k + d + 1 by omega, mul_add m _ 1, mul_one]
  exact Nat.add_le_add_left hm _

theorem box_degree {a b m M d : ℕ} (hm : 1 ≤ m) (hM : 1 ≤ M)
    (h : Box a b m M d) : d ≤ cap a b m M := by
  apply leading d (a + b)
  intro k
  have hj := h (k + d) (Nat.le_add_left ..)
  rw [Nat.add_sub_cancel] at hj
  refine (lower (a+b) k d).trans ?_
  refine (Nat.mul_le_mul_left _ hj).trans ?_
  have hleft := edge_bound hm k d a
  have hright := edge_bound (show 1 ≤ 2 * M by omega) k d b
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul hleft hright)).trans ?_
  rw [cap, pow_add (k + 1 + d)]
  exact le_of_eq (by ring)

theorem cap_mono {a b A B m M : ℕ} (hm : 1 ≤ m) (hM : 1 ≤ M)
    (ha : a ≤ A) (hb : b ≤ B) : cap a b m M ≤ cap A B m M := by
  apply Nat.mul_le_mul
  · exact Nat.factorial_le (Nat.add_le_add ha hb)
  exact Nat.mul_le_mul (Nat.pow_le_pow_right hm ha)
    (Nat.pow_le_pow_right (show 0 < 2 * M by omega) hb)

end FaceSelect
