module

public import LogRank.PrecisionBudget
public import LogRank.FrostRunRadix
public import LogRank.WeightTollBase

/-! The cheaper column selection covers every precision on the ramp. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FrostRun

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
open Slope
open WeightToll (bill grow)
open Precision (Radix)
variable {X Y Z V I : Type} {a b d j k m n p q r s t u v B C G K L : ℕ} {f : X → Y → Bool} {c : ℝ}
set_option exponentiation.threshold 66000

open Precision (exponent)

theorem retain (h : Radix p B L) (ha : a ≤ 253) :
    ((↑(L^a):ℝ))^(4*1920+8) ≤ (B:ℝ)^16366 := by
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast h.room.pos
  rw [← h.power,Nat.cast_pow,Nat.cast_pow,← pow_mul,← pow_mul]
  exact pow_le_pow_right₀ hl (by omega)

theorem budget (h : Dial p B L) (hc : Settings p s B k c)
    (ha₀ : 1 ≤ a) (ha : a ≤ 253) (hr : r ≤ B^(34627200*p)) :
    Frost.Budget r (B^a) (34627200*p) 1920 (exponent p) (L^a) (B^125) := by
  have hb := hc.toParameters.lo
  have hB : 0 < B := by omega
  have hu := quadratic_width hb hr
  have hh : B ≤ B^a := Nat.le_self_pow (by omega) _
  refine ⟨hb.trans hh,h.higher ha₀,?_,?_,h.old.precision a,?_⟩
  · have hp : B ≤ (L^a)^120 := by
      rw [← pow_mul,Nat.mul_comm,pow_mul,h.old.power]; exact hh
    rw [exponent,pow_mul]
    exact (Nat.le_succ _).trans (hu.trans (Nat.pow_le_pow_left hp _))
  · exact (h.old.width a _).trans (Ribbon.width (hb.trans hh)
      (hr.trans (Nat.pow_le_pow_left hh _)))
  have hlog := log_polynomial hb (show 2*(34627200*p)+2 ≤ B by have := hc.cap;omega)
    (by omega) hu
  rw [Nat.cast_add,Nat.cast_one] at hlog
  have he : 0 ≤ Real.log ((↑(r^2+r):ℝ)+1) := log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have h₂ : (2:ℝ) ≤ B := by exact_mod_cast hb
  have h₁ : 1 ≤ (B:ℝ)^16368 := one_le_pow₀ (b_one hb)
  apply le_trans (add_le_add le_rfl (mul_le_mul (retain h.old ha) hlog he (by positivity)))
  rw [← pow_add,Nat.cast_pow,← pow_mul,show (16366:ℕ)+2=16368 by decide]
  apply le_trans _ (pow_le_pow_right₀ (b_one hb) (by decide : 16368+1 ≤ 125*131))
  rw [pow_succ' (B:ℝ) 16368]
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ (B:ℝ)^16368)]

end LogRank.FrostRun
