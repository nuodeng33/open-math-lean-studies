module

public import TensorFrontiers.TR19.Hurwitz.Basic

/-!
# Converting the divisibility condition to the Hurwitz–Radon number
-/

@[expose] public section

set_option autoImplicit false

namespace TensorFrontiers.TR19

/-- Exponent of two in the basic dimension for `s` skew generators. -/
def hrExponent (s : ℕ) : ℕ :=
  4 * (s / 8) +
    if s % 8 = 0 then 0 else if s % 8 = 1 then 1 else if s % 8 ≤ 3 then 2 else 3

theorem hrDim_eq_pow (s : ℕ) : hrDim s = 2 ^ hrExponent s := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    by_cases hs : 8 ≤ s
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hs
      rw [add_comm, hrDim_add_eight, ih r (by omega)]
      have he : hrExponent (r + 8) = 4 + hrExponent r := by
        unfold hrExponent
        rw [Nat.add_mod_right, Nat.add_div_right r (by decide : 0 < 8)]
        omega
      rw [he, pow_add]
      rfl
    · have : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem hrDim_pos (s : ℕ) : 0 < hrDim s := by
  rw [hrDim_eq_pow]
  exact Nat.pow_pos (by decide)

private theorem exponent_le (k a : ℕ) :
    hrExponent (k - 1) ≤ a ↔ k ≤ 8 * (a / 4) + 2 ^ (a % 4) := by
  have h : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  unfold hrExponent
  rcases h with h|h|h|h <;> rw [h] <;> split_ifs <;> norm_num <;> omega

theorem hrAdmissible_iff (k q : ℕ) (hq : 0 < q) : HRAdmissible k q ↔ k ≤ rho q := by
  rw [HRAdmissible, hrDim_eq_pow, Nat.prime_two.pow_dvd_iff_le_factorization hq.ne', rho]
  exact exponent_le k (q.factorization 2)

end TensorFrontiers.TR19
