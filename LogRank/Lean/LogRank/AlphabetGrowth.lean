module

public import LogRank.RoundEnergy

/-! A single bound on all word lengths controls the growth of the alphabet. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rounds

open Finset Matrix Real Filter
variable {I X Y Z L : Type} {b n k d t m c r j : ℕ}


def limit (s : ℕ) := 1024 * (s+1)^3

theorem budget_mono {s S : ℕ} (hs : s ≤ S) : limit s ≤ limit S :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hs) _)

theorem power_price (s : ℕ) : (s+1)+(2*s+4)*s ≤ limit s := by
  unfold limit
  nlinarith only [Nat.zero_le s,Nat.zero_le (s^2),Nat.zero_le (s^3)]

theorem length_price (s : ℕ) : 64*(2*s+4) ≤ limit s := by
  unfold limit
  nlinarith only [Nat.zero_le s,Nat.zero_le (s^2),Nat.zero_le (s^3)]

theorem room_power {s a : ℕ} (hb : 2^limit s ≤ b) (ha : a ≤ limit s) :
    2^a ≤ b := (Nat.pow_le_pow_right (by decide) ha).trans hb

theorem room_nat {s a : ℕ} (hb : 2^limit s ≤ b) (ha : a ≤ limit s) :
    a ≤ b := (Nat.lt_two_pow_self.le).trans (room_power hb ha)

theorem room_base {s : ℕ} (hb : 2^limit s ≤ b) : 32 ≤ b :=
  room_nat hb ((by omega : 32 ≤ 64*(2*s+4)).trans (length_price s))

theorem letter_jump (d c : ℕ) :
    jump d c + 1 ≤ (c+1) * 2^(2*d+4) := by
  apply le_trans _ (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self.le))
  unfold jump keys
  nlinarith only [Nat.zero_le d,Nat.zero_le c]

theorem rounds_jump (d t c : ℕ) :
    roundsSize d t c + 1 ≤ (c+1) * (2^(2*d+4))^t := by
  induction t generalizing c with
  | zero => simp [roundsSize]
  | succ t ih =>
    rw [roundsSize,pow_succ' _ t,← Nat.mul_assoc]
    exact (ih _).trans (Nat.mul_le_mul_right _ (letter_jump d c))

end LogRank.Rounds
