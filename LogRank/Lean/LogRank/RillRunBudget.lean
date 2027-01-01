module

public import LogRank.RillRunPlan
public import LogRank.FrostPass

/-! Fit the detector widths and the per-pass selection cost at every precision. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RillRun

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
variable {X Y Z V I : Type} {a b d e j k l m n p q r s t u v B C G K L : ℕ}
    {f : X → Y → Bool} {c : ℝ}

theorem tally_bounds (n : ℕ) :
    64*n^2+8*n+3 ≤ tally n*131 ∧ tally n*131+2 ≤ energy n+38 := by
  rw [tally,energy,show (n+3)^2=n^2+6*n+9 by ring]
  omega

namespace Plan
variable (h : Plan n p s B k L c)
include h

theorem higher (ha : 1 ≤ a) :
    Frost.Scale (16*n) (exponent n k) (L^a) := by
  obtain ⟨b,he,hb⟩ := h.valid
  refine ⟨b^a,?_,Frost.raise_base hb (Nat.le_self_pow (by omega) _)⟩
  rw [he,← pow_mul,← pow_mul,Nat.mul_comm]

theorem precision (a : ℕ) : (B^a)^16 = (L^a)^(16*n) := by
  rw [← h.perfect,← pow_mul,← pow_mul,← pow_mul]
  ring

theorem width (a r : ℕ) :
    MatchScale.cutWidth r (16*n) (L^a) ≤ Jet.SharpCross.cutWidth r ((B^a)^16) := by
  have := h.large
  have hp := h.valid.pos
  rw [MatchScale.cutWidth,Jet.SharpCross.cutWidth,h.precision,← pow_mul _ (16*n)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) (by omega))

theorem retain (ha : a ≤ n^2) :
    ((↑(L^a):ℝ))^(4*(16*n)+8) ≤ (B:ℝ)^(64*n^2+8*n) := by
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast h.valid.pos
  rw [← h.perfect,Nat.cast_pow,Nat.cast_pow,← pow_mul,← pow_mul]
  apply pow_le_pow_right₀ hl
  exact (Nat.mul_le_mul_right _ ha).trans_eq (by ring)

theorem budget (ha₀ : 1 ≤ a) (ha : a ≤ n^2) (hr : r ≤ B^k) :
    Frost.Budget r (B^a) k (16*n) (exponent n k) (L^a) (B^tally n) := by
  have hb := h.toParameters.lo
  have hB : 0 < B := by omega
  have hu := quadratic_width hb hr
  have hh : B ≤ B^a := Nat.le_self_pow (by omega) _
  refine ⟨hb.trans hh,h.higher ha₀,?_,?_,h.precision a,?_⟩
  · have hp : B ≤ (L^a)^n := by
      rw [← pow_mul,Nat.mul_comm,pow_mul,h.perfect]; exact hh
    rw [exponent,pow_mul]
    exact (Nat.le_succ _).trans (hu.trans (Nat.pow_le_pow_left hp _))
  · exact (h.width a _).trans (Ribbon.width (hb.trans hh)
      (hr.trans (Nat.pow_le_pow_left hh _)))
  have hlog := log_polynomial hb (show 2*k+2 ≤ B by have := h.cap;omega) (by omega) hu
  rw [Nat.cast_add,Nat.cast_one] at hlog
  have he : 0 ≤ Real.log ((↑(r^2+r):ℝ)+1) := log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have h₂ : (2:ℝ) ≤ B := by exact_mod_cast hb
  have h₁ : 1 ≤ (B:ℝ)^(64*n^2+8*n+2) := one_le_pow₀ (b_one hb)
  apply le_trans (add_le_add le_rfl (mul_le_mul (h.retain ha) hlog he (by positivity)))
  rw [← pow_add,Nat.cast_pow,← pow_mul]
  apply le_trans _ (pow_le_pow_right₀ (b_one hb) (tally_bounds n).1)
  rw [pow_succ' (B:ℝ) (64*n^2+8*n+2)]
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ (B:ℝ)^(64*n^2+8*n+2))]

end Plan

end LogRank.RillRun
