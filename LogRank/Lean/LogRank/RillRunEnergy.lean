module

public import LogRank.RillRunSchedule
public import LogRank.RillRunGrade
public import LogRank.WeightTollEnergy

/-! Control the cumulative radius and the charged alphabet. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RillRun

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
variable {X Y Z V I : Type} {a b d e j k l m n p q r s t u v B C G K L : ℕ}
    {f : X → Y → Bool} {c : ℝ}

open WeightToll (bill grow)
variable {w : Z → ℕ} {z : X → Z → ℝ}

def radius (n B : ℕ) (c : ℝ) (t : ℕ) := (B:ℝ)^(64*n+34)*(c^(2*n+9))^t

def updated (n B G : ℕ) (w : Z → ℕ) (c : ℝ) (z : X → Z → ℝ) :=
  Square.inflate (grow B G w c) (c • (c^(n+2) • z))

namespace Plan

variable (h : Plan n p s B k L c)
include h

theorem charged [Fintype Z] (ha : a ≤ n^2)
    (hz : Width (B^a) (charge n B t+stepCost k*(2*k)) w z) :
    Width B (charge n B (t+1)) w z := by
  have hB := h.toParameters.lo
  have hn := h.large
  have hc : stepCost k ≤ B := by unfold stepCost;have := h.cap;omega
  have hk : 2*k ≤ B := by have := h.cap;omega
  have he : stepCost k*(2*k) ≤ charge n B t := by
    apply (Nat.mul_le_mul hc hk).trans
    rw [← sq]
    exact le_trans (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3))
      (Nat.le_mul_of_pos_right _ (by positivity : 0 < (2*n^2)^t))
  apply Slope.back hB _ hz
  apply (Nat.mul_le_mul ha (Nat.add_le_add le_rfl he)).trans_eq
  rw [charge,charge,pow_succ _ t]
  ring

theorem inject (hr : Allowed n p a t) :
    ((2*k:ℕ):ℝ)*((B:ℝ)*MatchScale.cutScale (16*n) (L^a))^2 ≤ radius n B c t := by
  have hb := h.toParameters.small
  have hk : 2*k ≤ B := by have := h.cap;omega
  have h₂ : (2:ℝ)^2 ≤ B := by exact_mod_cast (show 4 ≤ B by omega)
  rw [MatchScale.cutScale,mul_pow,mul_pow,Nat.cast_pow,← pow_mul (L:ℝ),← pow_mul (L:ℝ)]
  apply le_trans (mul_le_mul (Nat.cast_le.mpr hk)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂ (by positivity)) (sq_nonneg _))
    (by positivity) (by positivity))
  rw [radius,h.radix,h.base]
  simp only [← pow_mul,← pow_add]
  apply pow_le_pow_right₀ h.one
  unfold Allowed at hr
  linarith only [hr]

theorem last (ht : t ≤ rounds n*p) : radius n B c t ≤ (B:ℝ)^energy n := by
  rw [radius,h.base,← pow_mul,← pow_mul,← pow_add,← pow_mul]
  apply pow_le_pow_right₀ h.one
  apply (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ ht)).trans
  unfold rounds energy
  have hh := Nat.mul_le_mul_right p (h.large)
  nlinarith only [hh,Nat.zero_le p,Nat.zero_le (n^2*p)]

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
      (en (bill B (2*G) w (z x))+(↑(2*k):ℝ)*((B:ℝ)*MatchScale.cutScale (16*n) (L^a))^2)) (x : X) :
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

end LogRank.RillRun
