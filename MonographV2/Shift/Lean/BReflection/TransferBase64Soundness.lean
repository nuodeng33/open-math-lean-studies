import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Algebra.Algebra.Basic
/- Derived from the verified TransferSoundness key semantics, now using base 64. -/
namespace MultiplicationBudget.BReflection.TransferBase64

def evalMKey {A : Type*} [CommRing A] (x : ℕ → A) : ℕ → ℕ → ℕ → A
  | 0, _, _ => 1
  | k + 1, idx, mk => (x idx) ^ (mk % 64) * evalMKey x k (idx + 1) (mk / 64)

def mkeyExpsLe : ℕ → ℕ → ℕ → Bool
  | 0, _, mk => Nat.beq mk 0
  | k + 1, d, mk => Nat.ble (mk % 64) d && mkeyExpsLe k d (mk / 64)

def allExpsLe (n d : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (mk, _) :: rest => mkeyExpsLe n d mk && allExpsLe n d rest

lemma evalMKey_zero {A : Type*} [CommRing A] (x : ℕ → A) :
    ∀ (k idx : ℕ), evalMKey x k idx 0 = 1
  | 0, _ => rfl
  | k + 1, idx => by
    simp only [evalMKey, Nat.zero_mod, pow_zero, Nat.zero_div, one_mul]
    exact evalMKey_zero x k (idx + 1)

lemma evalMKey_add_of_le {A : Type*} [CommRing A] (x : ℕ → A) {d1 d2 : ℕ} (hd : d1 + d2 ≤ 63) :
    ∀ (k idx mk1 mk2 : ℕ), mkeyExpsLe k d1 mk1 = true → mkeyExpsLe k d2 mk2 = true →
      evalMKey x k idx (mk1 + mk2) = evalMKey x k idx mk1 * evalMKey x k idx mk2
  | 0, _, _, _, _, _ => by simp only [evalMKey, mul_one]
  | k + 1, idx, mk1, mk2, h1, h2 => by
    dsimp only [mkeyExpsLe] at h1 h2
    rw [Bool.and_eq_true, Nat.ble_eq] at h1 h2
    have hmod : (mk1 + mk2) % 64 = mk1 % 64 + mk2 % 64 := by omega
    have hdiv : (mk1 + mk2) / 64 = mk1 / 64 + mk2 / 64 := by omega
    simp only [evalMKey, hmod, hdiv, pow_add,
      evalMKey_add_of_le x hd k (idx + 1) _ _ h1.2 h2.2]
    ring

def evalSPoly {A : Type*} [CommRing A] (n : ℕ) (x : ℕ → A) : List (ℕ × ℕ) → A
  | [] => 0
  | (mk, c) :: rest => (c : A) * evalMKey x n 0 mk + evalSPoly n x rest

#print axioms evalMKey_zero
#print axioms evalMKey_add_of_le
end MultiplicationBudget.BReflection.TransferBase64
