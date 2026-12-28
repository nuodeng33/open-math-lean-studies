module

public import LogRank.SquareSlotLocal

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

variable {Z : Type} [Fintype Z] {d s N a b : ℕ} {v f : Key Z d → ℝ}
    {X L : ℝ}

def absorbRate (d : ℕ) : ℝ := 4 * (1 + (3^d:ℝ)^2 * 130)
def tilt (d s : ℕ) := (absorbRate d * (4*((d:ℝ)+1)))^(s^2)
def basePrice (d : ℕ) := routeFee d * fee d

theorem absorbRate_ge (d : ℕ) : 1 ≤ absorbRate d := by
  unfold absorbRate
  nlinarith [sq_nonneg ((3:ℝ)^d)]

theorem tiltBase_ge (d : ℕ) : 1 ≤ absorbRate d * (4*((d:ℝ)+1)) :=
  one_le_mul_of_one_le_of_one_le (absorbRate_ge _) (by linarith [Nat.cast_nonneg (α := ℝ) d])

theorem tilt_ge (d s : ℕ) : 1 ≤ tilt d s := one_le_pow₀ (tiltBase_ge _)

theorem tilt_pos (d s : ℕ) : 0 < tilt d s := zero_lt_one.trans_le (tilt_ge _ _)

theorem tilt_mono (d : ℕ) : Monotone (tilt d) := fun _ _ h =>
  pow_le_pow_right₀ (tiltBase_ge d) (Nat.pow_le_pow_left h _)

theorem convex_shared (h : s+s < a+b) : s^2*2+(s+s+1) ≤ a^2 + b^2 := by
  have hh : ((s:ℤ)+s+1)^2 ≤ ((a:ℤ)+b)^2 := by
    exact_mod_cast Nat.pow_le_pow_left (show s+s+1 ≤ a+b from h) 2
  have he : (s:ℤ)^2*2+(s+s+1) ≤ (a:ℤ)^2+b^2 := by
    nlinarith [sq_nonneg ((a:ℤ)-b)]
  exact_mod_cast he

theorem convex_gap (h : s+s ≤ a+b) (hp : s < a ∨ s < b) :
    s^2*2+1 ≤ a^2+b^2 := by
  rcases h.eq_or_lt with h|h
  · have he : (s:ℤ)+s = (a:ℤ)+b := by exact_mod_cast h
    have hg : 1 ≤ ((a:ℤ)-b)^2 := by
      rcases hp with hp|hp
      · have hh : (b:ℤ)+1 ≤ a := by exact_mod_cast (show b+1 ≤ a by omega)
        nlinarith [sq_nonneg ((a:ℤ)-b-1)]
      have hh : (a:ℤ)+1 ≤ b := by exact_mod_cast (show a+1 ≤ b by omega)
      nlinarith [sq_nonneg ((b:ℤ)-a-1)]
    have hl : (s:ℤ)^2*2+1 ≤ (a:ℤ)^2+b^2 := by nlinarith [congrArg (· ^2) he]
    exact_mod_cast hl
  exact (show s^2*2+1 ≤ s^2*2+(s+s+1) by omega).trans (convex_shared h)

theorem tilt_gap (h : s+s ≤ a+b) (hp : s < a ∨ s < b) (d : ℕ) :
    tilt d s ^ 2 * absorbRate d ≤ tilt d a * tilt d b := by
  have hl : 0 ≤ absorbRate d := zero_le_one.trans (absorbRate_ge d)
  have hh := le_mul_of_one_le_right hl (by linarith [Nat.cast_nonneg (α := ℝ) d] :
    (1:ℝ) ≤ 4*(d+1))
  refine (mul_le_mul_of_nonneg_left hh (sq_nonneg (tilt d s))).trans ?_
  unfold tilt
  rw [← pow_mul,← pow_succ,← pow_add]
  exact pow_le_pow_right₀ (tiltBase_ge _) (convex_gap h hp)

theorem tilt_shared (h : s+s < a+b) (d : ℕ) :
    tilt d s ^ 2 * absorbRate d * stepPrice d (s+s) ≤ tilt d a * tilt d b := by
  have hh : absorbRate d ≤ absorbRate d ^ (s+s+1) := by
    simpa only [pow_one] using pow_le_pow_right₀ (absorbRate_ge d) (show 1 ≤ s+s+1 by omega)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh
    (zero_le_one.trans (step_ge _ _))) (sq_nonneg (tilt d s))).trans ?_
  unfold tilt stepPrice
  rw [← mul_pow,← pow_mul,← pow_add,← pow_add]
  exact pow_le_pow_right₀ (tiltBase_ge _) (convex_shared h)

end LogRank.Square
