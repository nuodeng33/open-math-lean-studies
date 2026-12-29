module

public import LogRank.BlockQuadFrame
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! A dimension-free bound on the scalar readout and one step of the mean cost recurrence. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockQuad

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BlockTilt
variable {s t l α β ρ γ : ℝ}


theorem exp_cap (hs : 0 < s) (hn : (n:ℝ) ≤ s) :
    (1+1/s)^n ≤ 3 := by
  calc
    _ ≤ (exp (1/s))^n := pow_le_pow_left₀ (by positivity)
      (by rw [add_comm]; exact Real.add_one_le_exp _) _
    _ = exp ((n:ℝ)*(1/s)) := (Real.exp_natCast_mul _ _).symm
    _ ≤ exp 1 := Real.exp_le_exp.mpr (by rw [← mul_div_assoc,mul_one]; exact (div_le_one hs).mpr hn)
    _ ≤ 3 := Real.exp_one_lt_three.le

theorem total {w z m t l ρ : ℝ} (hm : 0 ≤ m) (ht : 0 ≤ t)
    (hr : 0 ≤ ρ) (hc : 16*ρ*l ≤ 1)
    (ha : w ≤ t*l) (hb : z ≤ t*l*(1+m)) :
    2*ρ*(3*w+z) ≤ t*(1+m/2) := by
  calc
    _ ≤ 2*ρ*(3*(t*l)+t*l*(1+m)) := by gcongr
    _ = (16*ρ*l)*(t*(4+m)/8) := by ring
    _ ≤ 1*(t*(4+m)/8) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ _ := by nlinarith only [ht,mul_nonneg ht hm]

end LogRank.BlockQuad
