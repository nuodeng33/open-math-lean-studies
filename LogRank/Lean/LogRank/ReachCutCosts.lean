module

public import LogRank.ReachCutBase
public import LogRank.PulseCost

/-! The probe support and retention fee on the common power schedule. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ReachCut

open Finset Real Matrix Jet Moment
open scoped Classical

variable {K e q r r₀ d p t g B a : ℕ}

theorem Ready.reserve (h : Ready d e g K p) :
    16 * (FacetFlow.base g d)^30 ≤ K := by
  have hg := h.budget.room.pos
  have ht : 16 ≤ FacetFlow.base g d := by
    exact h.budget.room.large.trans (Nat.le_self_pow (by have := h.budget.order; positivity) g)
  apply (Nat.mul_le_mul_right _ ht).trans
  rw [mul_comm,← pow_succ,FacetFlow.base,h.budget.scale,← pow_mul]
  apply Nat.pow_le_pow_right hg
  rw [show 1000*8*d*(30+1) = 31000*(8*d) by ring,
      show 8*d^2 = d*(8*d) by ring]
  exact Nat.mul_le_mul_right _ (le_trans (by decide) h.budget.order)

theorem Ready.width (h : Ready d e g K p) (r₀ : ℕ) :
    PrismSweep.width (budgetRank r₀ K) d (FacetFlow.base g d) ≤ (r₀+1)^2*K^16001 := by
  let t := FacetFlow.base g d
  have hk := h.pos
  have hr : 0 < budgetRank r₀ K := by unfold budgetRank; positivity
  have ha : budgetRank r₀ K + 1 ≤ 2 * budgetRank r₀ K := by omega
  rw [PrismSweep.width_eq,pow_add,mul_comm 4 d,pow_mul,h.power]
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 ha)).trans
  calc
    _ = (r₀+1)^2 * K^16000 * (16*t^30) := by
      unfold budgetRank t
      rw [← pow_mul, show 1000*4=4000 by decide, show 16000=12000+4000 by decide,
        pow_add K]
      ring
    _ ≤ (r₀+1)^2 * K^16000 * K := Nat.mul_le_mul_left _ h.reserve
    _ = _ := by rw [mul_assoc,pow_succ K 16000]

theorem Ready.scale (h : Ready d e g K p) :
    (PrismSweep.scale d (FacetFlow.base g d))^2 ≤ (K:ℝ)^4001 := by
  rw [PrismSweep.scale_eq,mul_pow,← pow_mul,
    show (2*d+15)*2 = d*4+30 by ring,pow_add,pow_mul,← Nat.cast_pow,h.power,
    Nat.cast_pow,← pow_mul,show 1000*4=4000 by decide,pow_succ (K:ℝ) 4000,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [show (4:ℝ)^2 = 16 by norm_num]
  exact_mod_cast h.reserve

theorem Ready.fee_factor (h : Ready d e g K p) :
    PrismSweep.fee K d (FacetFlow.base g d) ≤ (K:ℝ)^210001 := by
  have ht : 0 < FacetFlow.base g d := (h.budget.frost (by decide : 0 < 1000)).pos
  have hk := h.budget.real
  have hh : (FacetFlow.base g d:ℝ)^(4*d+8) ≤ (K:ℝ)^210000 := by
    have hp : 4*d+8 ≤ d*210 := by have := h.budget.order; omega
    have hc := Nat.pow_le_pow_right ht hp
    rw [pow_mul,h.power,← pow_mul,show 1000*210=210000 by decide] at hc
    exact_mod_cast hc
  rw [PrismSweep.fee,pow_succ (K:ℝ) 210000]
  have hp : 0 ≤ (K:ℝ)^210000 := by positivity
  linarith only [hh,hp,mul_le_mul_of_nonneg_left hk hp]

theorem Ready.fee (h : Ready d e g K p) (hr : r₀ ≤ K^p) :
    PrismSweep.fee K d (FacetFlow.base g d) * log (2*(budgetRank r₀ K:ℝ)+1) ≤ (K:ℝ)^210007 := by
  have hk := h.large16
  have hp := h.pos
  have hh : 2 * budgetRank r₀ K ≤ K^(e+3000) := by
    have hs := h.depth
    unfold slots at hs
    refine (Nat.mul_le_mul (show 2 ≤ K by omega) (h.rank_bound hr)).trans ?_
    rw [mul_comm,← pow_succ]
    exact Nat.pow_le_pow_right hp (by omega)
  have hc := Pulse.log_size h.budget hh
  rw [Nat.cast_mul,Nat.cast_ofNat] at hc
  rw [show 210007 = 210001+6 by decide,pow_add]
  exact mul_le_mul h.fee_factor hc (log_nonneg (le_add_of_nonneg_left (by positivity)))
    (by positivity)

end LogRank.ReachCut
