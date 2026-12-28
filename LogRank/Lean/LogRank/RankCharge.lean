module

public import LogRank.TotalAlphabet

/-! An explicit upper threshold for the rank of the list of scalar tests. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rounds

open Finset Matrix Real Filter
variable {I X Y Z L : Type} {b n k d t m c r j : ℕ}


variable {s : ℕ}

theorem small_power (hb : 2^limit s ≤ b) (hm : m ≤ s) : 2^(64*(2*m+4)) ≤ b :=
  room_power hb ((by omega : 64*(2*m+4) ≤ 64*(2*s+4)).trans (length_price s))

theorem quadratic_width (hb : 2 ≤ b) (h : r ≤ b^m) :
    r^2 + r + 1 ≤ b^(2*m+2) := by
  have hp : 0 < b := by omega
  have h₂ := Nat.pow_le_pow_left h 2
  rw [← pow_mul,Nat.mul_comm m 2] at h₂
  have h₁ := h.trans (Nat.pow_le_pow_right hp (show m ≤ 2*m by omega))
  have he : r^2 + r ≤ b^(2*m+1) := by
    rw [pow_succ]
    exact (Nat.add_le_add h₂ h₁).trans
      ((Nat.mul_two _).symm.le.trans (Nat.mul_le_mul_left _ hb))
  exact initial_size he hb

theorem rank_charge (hb : 2^limit s ≤ b) (hm : m ≤ s) (h : r ≤ b^m) :
    1 + (↑(b^16):ℝ)^64 * log ((↑(r^2+r):ℝ)+1) ≤ (b:ℝ)^1027 := by
  have hb₀ := room_base hb
  have hb' : 2 ≤ b := by omega
  have ht : 2*m+2 ≤ b := room_nat hb
    ((by omega : 2*m+2 ≤ 64*(2*s+4)).trans (length_price s))
  have hlog := log_polynomial hb' ht (by omega) (quadratic_width hb' h)
  rw [Nat.cast_add,Nat.cast_one] at hlog
  have hp : 2 ≤ (b:ℝ) := by exact_mod_cast hb'
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog
    (by positivity : (0:ℝ) ≤ (↑(b^16):ℝ)^64)))
  rw [Nat.cast_pow,← pow_mul,← pow_add,show 16*64+2 = 1026 by decide,
    pow_succ (b:ℝ) 1026]
  have he := one_le_pow₀ (n := 1026) (b_one hb')
  linarith only [he,mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ) ≤ (b:ℝ)^1026)]

end LogRank.Rounds
