module

public import LogRank.OrioleParam
public import LogRank.WeightTollEnergy

/-! Pay for the current measurement using the time already elapsed. No inverted auxiliary radix enters the row cost. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Oriole

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
variable {X Y Z V I : Type} {a b d e j k l m n p q r s t u v z₀ B C G K : ℕ}
    {f : X → Y → Bool} {c : ℝ}
open RillRun (grades slot charge updated grade_scaled grade_shift grade_enough slot_large grades_large)


open WeightToll (bill grow)
variable {w : Z → ℕ} {z : X → Z → ℝ}

namespace Plan

variable (h : Plan z₀ n p s B k c)
include h

theorem charged [Fintype Z] (ha : a ≤ n)
    (hz : Width (B^a) (RillRun.charge n B t+stepCost k*(2*k)) w z) :
    Width B (RillRun.charge n B (t+1)) w z := by
  have hB := h.toParameters.lo
  have hn := h.large
  have hc : stepCost k ≤ B := by unfold stepCost;have := h.cap;omega
  have hk : 2*k ≤ B := by have := h.cap;omega
  have he : stepCost k*(2*k) ≤ RillRun.charge n B t := by
    apply (Nat.mul_le_mul hc hk).trans
    rw [← sq]
    exact le_trans (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3))
      (Nat.le_mul_of_pos_right _ (by positivity : 0 < (2*n^2)^t))
  apply Slope.back hB _ hz
  apply (Nat.mul_le_mul (ha.trans (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) n)) (Nat.add_le_add le_rfl he)).trans_eq
  rw [RillRun.charge,RillRun.charge,pow_succ _ t]
  ring

theorem inject (hr : Allowed n p a t) :
    ((2*k:ℕ):ℝ)*((B:ℝ)*MatchScale.cutScale (16*a) B)^2 ≤ radius n B c t := by
  have hb := h.toParameters.small
  have hk : 2*k ≤ B := by have := h.cap;omega
  have h₂ : (2:ℝ)^2 ≤ B := by exact_mod_cast (show 4 ≤ B by omega)
  rw [MatchScale.cutScale,mul_pow,mul_pow]
  apply le_trans (mul_le_mul (Nat.cast_le.mpr hk)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂ (by positivity)) (sq_nonneg _))
    (by positivity) (by positivity))
  rw [radius,h.base]
  simp only [← pow_mul,← pow_add]
  apply pow_le_pow_right₀ h.one
  unfold Allowed at hr
  linarith only [hr,Nat.zero_le (n*p)]

theorem last (ht : t ≤ rounds n*p) : radius n B c t ≤ (B:ℝ)^energy n := by
  rw [radius,h.base,← pow_mul,← pow_mul,← pow_add,← pow_mul]
  apply pow_le_pow_right₀ h.one
  apply (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ ht)).trans
  unfold rounds energy
  have hh := Nat.mul_le_mul_right p (h.large)
  nlinarith only [hh,Nat.zero_le p]

theorem weak :
    ((1+(2*(k:ℝ))⁻¹)^2)^(2*k)*2 ≤ c := by
  rw [← pow_mul,Nat.mul_comm 2 (2*k),pow_mul]
  apply (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (budget_beta h.order) 2) (by norm_num : (0:ℝ) ≤ 2)).trans
  exact le_trans (by norm_num) h.floor

theorem lift_price [Fintype Z] [Fintype V] {u : V → ℕ} {z' : X → V → ℝ}
    (hg : 1 ≤ G) (hr : Allowed n p a t)
    (hz : ∀ x, en (bill B G w (z x)) ≤ radius n B c t)
    (hl : ∀ x, en (bill B (2*G) u (z' x)) ≤ ((1+(2*(k:ℝ))⁻¹)^2)^(2*k) *
      (en (bill B (2*G) w (z x))+(↑(2*k):ℝ)*((B:ℝ)*MatchScale.cutScale (16*a) B)^2)) (x : X) :
    en (bill B (grades n*G) u (updated n B G u c z' x)) ≤ radius n B c (t+1) := by
  have hc := h.one
  rw [updated,Square.inflate,Pi.smul_apply,Pi.smul_apply]
  apply (grade_shift h.large h.toParameters.lo hg u _ c).trans
  rw [WeightToll.bond,WeightToll.bond,Square.en_factor,Square.en_factor]
  have hh := (hl x).trans (mul_le_mul_of_nonneg_left
    (add_le_add ((WeightToll.relax h.toParameters.lo hg _ _).trans (hz x)) (h.inject hr))
    (by positivity))
  rw [← two_mul,← mul_assoc] at hh
  have hp : 0 ≤ radius n B c t := by unfold radius; positivity
  have ht := hh.trans (mul_le_mul_of_nonneg_right h.weak hp)
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (sq_nonneg _))
      (sq_nonneg _)) (sq_nonneg _)).trans_eq
  rw [radius,radius,pow_succ _ t]
  ring

end Plan

end LogRank.Oriole
