module

public import FourierSharing.Integral
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section
namespace MultiplicationBudget.FourierSharing
open FrequencyPacking DiscreteFourier Finset MeasureTheory
noncomputable section

open scoped BigOperators ComplexConjugate
variable {ι : Type} {U : Finset ι} {P : ι → Finset ℕ} {S : Finset ℕ} {j : ι}
variable {l : ι → ℕ} {h : ι → ℝ} {q : ℕ}
variable {K t L x p T : ℝ}

def count (t : ℝ) := ⌈64*t⌉₊

def copies (K x L : ℝ) := ⌈2^40*(x/K)*Real.logb 2 L⌉₊

lemma level (hl : 2 ≤ L) : 1 ≤ Real.logb 2 L := by
  have pos : 0 < L := by linarith
  have h := (Real.logb_le_logb (b := 2) (by norm_num) (by norm_num) pos).mpr hl
  rwa [Real.logb_self_eq_one (by norm_num)] at h

lemma count_bounds (ht : 4 ≤ t) : 64*t ≤ count t ∧ (count t:ℝ) ≤ 65*t := by
  refine ⟨Nat.le_ceil _,?_⟩
  unfold count
  linarith [Nat.ceil_lt_add_one (show 0 ≤ 64*t by linarith)]

lemma count_cost (ht : 4 ≤ t) (kp : 0 < K) (hl : 2 ≤ L) (px : 0 ≤ x)
    (sum : t*K/2 ≤ p) (cap : x ≤ 2*L*K) :
    16*count t*(x/p) ≤ 4160*L := by
  have tp : 0 < t := by linarith only [ht]
  have pp : 0 < p := lt_of_lt_of_le (by positivity) sum
  rw [←mul_div_assoc,div_le_iff₀ pp]
  linarith only [mul_le_mul_of_nonneg_right (count_bounds ht).2 px,
    mul_le_mul_of_nonneg_left cap tp.le,
    mul_le_mul_of_nonneg_left sum (by linarith : 0 ≤ L)]

lemma copies_cap (kp : 0 < K) (hl : 2 ≤ L) (px : 0 ≤ x) (cap : x ≤ 2*L*K) :
    (copies K x L : ℝ) ≤ 2^41*L*Real.logb 2 L + 1 := by
  have pos := zero_le_one.trans (level hl)
  have up := Nat.ceil_lt_add_one (show 0 ≤ (2:ℝ)^40*(x/K)*Real.logb 2 L by positivity)
  unfold copies
  linarith only [up,mul_le_mul_of_nonneg_right ((div_le_iff₀ kp).mpr cap) pos]

lemma sufficient (ht : 4 ≤ t) (kp : 0 < K) (hl : 2 ≤ L) (px : 0 ≤ x)
    (sum : t*K/2 ≤ p) (cap : x ≤ 2*L*K) :
    16*count t*(x/p)+(2*copies K x L:ℕ)+2 ≤ 2^71*L*Real.logb 2 L := by
  push_cast
  linarith only [count_cost ht kp hl px sum cap,copies_cap kp hl px cap,hl,
    mul_le_mul_of_nonneg_left (level hl) (by linarith : 0 ≤ L)]

end
end MultiplicationBudget.FourierSharing
