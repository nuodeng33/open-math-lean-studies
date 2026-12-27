module

public import LogRank.PenaltyCost

/-! All polynomial scales are simultaneous on the selected table.
Here H measures the prescribed polynomial in the binary rank length. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Correlation

def order (H : ℕ) := H*(H^2+1)*2

def trial (H : ℕ) := exponent (256*H) (order H)

def total (R H : ℕ) := loss (trial H) H (hardExponent H) R

theorem trials {H : ℕ} (h : 0 < H) : 0 < trial H ∧ trial H ≤ 4096*H^4 := by
  unfold trial exponent order
  have hp := one_le_pow₀ (show 1 ≤ H from h) (n := 2)
  exact ⟨by positivity,by nlinarith only [Nat.mul_le_mul_left (H^2) hp]⟩

theorem price_bound {R H : ℕ} (h : height R ≤ H) : total R H ≤ 2^49*H^14 := by
  have hp := (height_pos _).trans_le h
  have ht := (trials hp).2
  have huv : 2+height R ≤ 3*H := by omega
  have hu : 2*H+1 ≤ 3*H := by omega
  have hv : trial H+1 ≤ 4097*H^4 := by have := pow_pos hp 4; omega
  calc
    _ ≤ 3*H*(4096*H^4) + H*(3*H)*((2^33*H^8)*(4097*H^4)) :=
      Nat.add_le_add (Nat.mul_le_mul huv ht) (Nat.mul_le_mul (Nat.mul_le_mul h hu)
        (Nat.mul_le_mul_left _ hv))
    _ = 12288*H^5+105578886070272*H^14 := by ring
    _ ≤ 2^49*H^14 := by
      have := Nat.pow_le_pow_right hp (by decide : 5 ≤ 14)
      omega

end LogRank.Correlation
