module

public import LogRank.AddressPanelRank

/-! Lengths and alphabet costs for the balanced even grid. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ParityGrid

open Finset Grid Signal FourTree LogRank.Positive
variable {n t m q N k u : ℕ} {X Y I : Type}


def side (n : ℕ) := 3^n * (2*(n+1))
def letters (n : ℕ) := alphabet n (side n) (2*(2*(n+1)))
def cap (n : ℕ) := (7*letters n)^(2^n)

theorem side_eq (n : ℕ) : side n = 2 * FourTree.width n := by
  rw [side,FourTree.width]
  ring

theorem side_even (n : ℕ) : Even (side n) := by
  rw [side_eq,two_mul]
  exact ⟨_,rfl⟩

theorem side_pos (n : ℕ) : 0 < side n := by unfold side; positivity

theorem letters_pos (n : ℕ) : 0 < letters n := alphabet_pos n _ (side_pos n)

theorem letters_small (hn : 0 < n) : 7*letters n ≤ 2^(16*(n+1)) := by
  have hs : side n ≤ 2^(3*n+1) := by
    rw [side_eq,pow_succ' _ (3*n)]
    exact Nat.mul_le_mul_left _ (width_bounds hn).2
  unfold letters alphabet
  rw [← Nat.mul_assoc 7,← Nat.mul_assoc 7,← Nat.mul_assoc 7]
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul (by decide : 7*4 ≤ 2^5) hs)))
  rw [show (4:ℕ) = 2^2 by decide,← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem cap_height (hn : 0 < n) : height (cap n+1) ≤ 40*n*2^n := by
  have hh : cap n ≤ 2^((16*(n+1))*2^n) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (letters_small hn) _
  apply (height_succ _).trans
  apply le_trans (Nat.succ_le_succ (height_mono hh))
  rw [height,Nat.log_pow (by decide : 1 < 2)]
  have h := Nat.mul_le_mul_right (2^n) (by omega : 16*(n+1)+2 ≤ 40*n)
  rw [Nat.add_mul] at h
  have hp := Nat.two_pow_pos n
  omega

end LogRank.ParityGrid
