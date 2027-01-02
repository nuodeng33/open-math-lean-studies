module

public import LogRank.OriolePlan
public import LogRank.OrioleParam
public import LogRank.Pilgrim
public import LogRank.DeltaFit

/-! The same base covers the rank descent and every allowed precision on the ramp. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Oriole

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine

theorem tally_bounds (n : ℕ) :
    64*n+7 ≤ tally n*131 ∧ tally n*131+2 ≤ energy n+38 := by
  unfold tally energy
  omega

variable {z₀ n p s B k a r : ℕ} {c : ℝ}

private theorem precision_scale (h : Plan z₀ n p s B k c) (ha₀ : 1 ≤ a)
    (hcap : a+z₀ ≤ n) :
    Nacre.Scale (16*a) (min (16*a) z₀) (2*k+2) B := by
  have hz := h.stage
  have hsq : a ≤ (min (16*a) z₀)^2 := by
    rcases le_total (16*a) z₀ with h₁|h₁
    · rw [min_eq_left h₁]
      exact le_trans (by omega : a ≤ 16*a) (Nat.le_self_pow (by decide) _)
    rw [min_eq_right h₁,← h.exactRoot]
    omega
  have he : 2*k+2 ≤ 2^15*n^2*p := by
    have hk := h.order
    rw [h.count,size,Nat.mul_assoc] at hk
    rw [h.count,size,Nat.mul_assoc 512,Nat.mul_assoc (2^15)]
    omega
  have ht : 2^(2^40*n^2*p) ≤ B := by
    rw [pow_mul 2 (2^40*n^2),h.power]
    exact Nat.pow_le_pow_left h.deep _
  exact Pilgrim.scale h.large (by omega) (by omega) (by omega)
    (min_le_left _ _) (Nat.mul_le_mul_left 16 hsq) h.many he ht

theorem Plan.budget (h : Plan z₀ n p s B k c) (ha₀ : 1 ≤ a)
    (hcap : a+z₀ ≤ n) (hr : r ≤ B^k) :
    DeltaFit.Budget r (B^a) k (16*a) (min (16*a) z₀) (2*k+2) B (B^tally n) := by
  have hb := h.toParameters.lo
  have hu := quadratic_width hb hr
  have hh : B ≤ B^a := Nat.le_self_pow (by omega) _
  have hp : (B^a)^16 = B^(16*a) := by rw [← pow_mul,Nat.mul_comm a]
  refine ⟨hb.trans hh,precision_scale h ha₀ hcap,(Nat.le_succ _).trans hu,?_,hp,?_⟩
  · apply le_trans _ (Ribbon.width (hb.trans hh) (hr.trans (Nat.pow_le_pow_left hh _)))
    rw [MatchScale.cutWidth,Jet.SharpCross.cutWidth,hp,← pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have hlog := log_polynomial hb (show 2*k+2 ≤ B by have := h.cap; omega) (by omega) hu
  rw [Nat.cast_add,Nat.cast_one] at hlog
  have h₂ : (2:ℝ) ≤ B := by exact_mod_cast hb
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog
    (by positivity : 0 ≤ (B:ℝ)^(4*(16*a)+8*min (16*a) z₀+4))))
  rw [← pow_add,Nat.cast_pow,← pow_mul]
  have ht := (tally_bounds n).1
  have hq := min_le_right (16*a) z₀
  let m := 4*(16*a)+8*min (16*a) z₀+4+2
  apply le_trans _ (pow_le_pow_right₀ (b_one hb) (show m+1 ≤ tally n*131 by
    unfold m; omega))
  rw [pow_succ' (B:ℝ) m]
  have h₁ : 1 ≤ (B:ℝ)^m := one_le_pow₀ (b_one hb)
  change 1 + (B:ℝ)^m ≤ _
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ (B:ℝ)^m)]

end LogRank.Oriole
