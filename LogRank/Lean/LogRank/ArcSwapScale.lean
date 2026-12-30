module

public import LogRank.ArcSwapAct
public import LogRank.ArcSwapDark
public import LogRank.ArcSwapSplit
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Rebalance the scale after a new mark. The cost for all the old
positions together is bounded by an absolute constant. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc.Swap

open Equiv Finset Real Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z U V : Type} [Fintype Z] [Fintype U] [Fintype V] {d k h n m s : ℕ}
    {H G J : Op Z d} {f : Coef Z d} {r t u a b C X : ℝ}


theorem shrink (hp : 1 ≤ h) (hk : h+1 ≤ d) (hu : 1 ≤ u) (hd : u^2*h ≤ (d:ℝ)) :
    ∃ t : ℝ, 1 ≤ t ∧ t ≤ u ∧ t^2*((h+1:ℕ):ℝ) ≤ d ∧
      (((u/t)^2)^(h+1))^2 ≤ 64 := by
  have hp' : (1:ℝ) ≤ h := by exact_mod_cast hp
  have hh : 0 < (h:ℝ) := zero_lt_one.trans_le hp'
  have hu' := zero_lt_one.trans_le hu
  by_cases he : u^2*((h+1:ℕ):ℝ) ≤ d
  · exact ⟨u,hu,le_rfl,he,by rw [div_self hu'.ne',one_pow,one_pow,one_pow]; norm_num⟩
  let t := Real.sqrt ((d:ℝ)/((h+1:ℕ):ℝ))
  have ht : 1 ≤ t := by
    unfold t
    rw [Real.one_le_sqrt]
    exact (one_le_div (by positivity)).mpr (by exact_mod_cast hk)
  have ht' := zero_lt_one.trans_le ht
  have hh' : t^2 * ((h+1:ℕ):ℝ) = d := by
    unfold t
    rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ (by positivity)]
  have htu : t ≤ u := by
    apply (sq_le_sq₀ ht'.le hu'.le).mp
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < ((h+1:ℕ):ℝ))
    exact hh'.trans_le (le_of_not_ge he)
  refine ⟨t,ht,htu,hh'.le,?_⟩
  have hb : (u/t)^2 ≤ 1/h+1 := by
    rw [div_pow,div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ hh
    apply hd.trans_eq
    rw [← hh']
    push_cast
    field_simp
    ring
  have hi : ((u/t)^2)^h ≤ 3 := by
    apply (pow_le_pow_left₀ (sq_nonneg _) (hb.trans (Real.add_one_le_exp _)) h).trans
    rw [← Real.exp_natCast_mul,mul_one_div,div_self hh.ne']
    exact Real.exp_one_lt_three.le
  have hm : (u/t)^2 ≤ 2 := by
    apply hb.trans
    linarith only [(div_le_one hh).mpr hp']
  rw [pow_succ]
  apply (pow_le_pow_left₀ (by positivity) (mul_le_mul hi hm (sq_nonneg _) (by norm_num)) 2).trans
  norm_num

def Rate (M : ℝ → Rect Z d U) : Prop :=
  ∀ u t : ℝ, 1 ≤ t → t ≤ u → Moves (M u) (M t) ((u/t)^2)

def Weight (d : ℕ) (r : ℝ) := (d:ℝ)^2 * r^4

theorem charge (hp : 1 ≤ h) (hd : u^2*h ≤ (d:ℝ))
    (hC : 1 ≤ C) (hr : (2:ℝ)^16*C*(d:ℝ)^3 ≤ r^2) :
    (16*u^2)^2 * (d:ℝ)^6 * 64 * 16^2 * C ≤ Weight d r := by
  have hc := zero_le_one.trans hC
  have hu : u^2 ≤ (d:ℝ) :=
    (le_mul_of_one_le_right (sq_nonneg _) (by exact_mod_cast hp : (1:ℝ) ≤ h)).trans hd
  have hb : (16*u^2)^2 ≤ (16*(d:ℝ))^2 :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hu (by norm_num)) 2
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (d:ℝ)^6))
      (by norm_num : (0:ℝ) ≤ 64)) (by norm_num : (0:ℝ) ≤ 16^2)) hc).trans
  unfold Weight
  rw [show (4:ℕ) = 2*2 by decide,pow_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr 2)
    (sq_nonneg (d:ℝ)))
  have hc' : C ≤ C^2 := by nlinarith only [hC]
  have haux := mul_le_mul_of_nonneg_left hc' (by positivity : 0 ≤ (d:ℝ)^8)
  nlinarith only [haux,mul_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) d) 8) hc]

end LogRank.Square.Fast.Arc.Swap
