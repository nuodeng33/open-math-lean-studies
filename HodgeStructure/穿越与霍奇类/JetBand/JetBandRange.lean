import JetBandImage
import Mathlib.Data.Nat.Factorial.Basic

namespace JetBand

def Room (d u v c k : ℕ) : Prop := u*c*Nat.factorial k ≤ v*d^k

variable {k j n d u v c : ℕ}

theorem room_step (hd : k+1 ≤ d) (h : Room d u v c k) : Room d u v c (k+1) := by
  unfold Room at *
  rw [Nat.factorial_succ,pow_succ]
  calc
    u*c*((k+1)*Nat.factorial k) = u*c*Nat.factorial k*(k+1) := by ring
    _ ≤ v*d^k*d := Nat.mul_le_mul h hd
    _ = _ := by ring

theorem room_longer (h : Room d u v c k) (hk : k ≤ j) (hd : j ≤ d) :
    Room d u v c j := by
  induction j,hk using Nat.le_induction with
  | base => exact h
  | succ i _ ih => exact room_step hd (ih (by omega))

theorem room_for_rows {b i : ℕ} (h : Room d u v c k) (hd : n ≤ d)
    (hi : k+1 ≤ i) (hs : i + b = n+1) :
    b ≤ n-k ∧ Room d u v c (n-b) :=
  ⟨by omega, room_longer h (by omega) (by omega)⟩

theorem room_four (hd : 324 ≤ d) : Room d 2 1 (27*d^2-1) (3*(2-1)) := by
  change 2*(27*d^2-1)*6 ≤ 1*d^3
  calc
    _ ≤ 2*(27*d^2)*6 := Nat.mul_le_mul_right 6 (Nat.mul_le_mul_left 2 (Nat.sub_le _ _))
    _ = 324*d^2 := by ring
    _ ≤ d*d^2 := Nat.mul_le_mul_right _ hd
    _ = _ := by ring

end JetBand
