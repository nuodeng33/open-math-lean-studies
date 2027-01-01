import ConeActionTrees
import Mathlib.Data.Nat.Prime.Int

namespace ConeAction

theorem no_common_divisor {I : Type*} {count : I → ℤ} {m : ℕ} {B : ℕ → ℕ}
    (large : ∀ p : ℕ, Nat.Prime p → 2 * m < B p)
    (test : ∀ p : ℕ, Nat.Prime p → (∀ i, (p : ℤ) ∣ count i) → B p ≤ 2 * m)
    {p : ℕ} (hp : Nat.Prime p) : ∃ i, ¬(p : ℤ) ∣ count i := by
  by_contra! h
  exact not_le.mpr (large p hp) (test p hp h)

theorem unit_count {n : ℤ} (h : ∀ p : ℕ, Nat.Prime p → ¬(p : ℤ) ∣ n) :
    n = 1 ∨ n = -1 := by
  have hn : n.natAbs = 1 := by
    by_contra ha
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd ha
    exact h p hp (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd))
  omega

theorem one_chord {n : ℤ} (test : ∀ p : ℕ, Nat.Prime p → (p : ℤ) ∣ n → (6 : ℕ) ≤ 2 * 1) :
    n = 1 ∨ n = -1 := by
  apply unit_count
  intro p hp
  obtain ⟨_, h⟩ := no_common_divisor (count := fun _ : Unit => n) (m := 1)
    (B := fun _ => 6) (by intros; decide) (fun q hq h => test q hq (h ())) hp
  exact h

theorem parity_transfer {n k : ℤ} (h : n = 1 ∨ n = -1) (hk : 2 ∣ k - n) : k ≠ 0 := by
  omega

end ConeAction
