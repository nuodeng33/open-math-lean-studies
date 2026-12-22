module

public import ShiftProfiles.Choice

@[expose] public section
namespace MultiplicationBudget.ShiftProfiles
open Polynomial CutRanks Variations
noncomputable section

open SecondTerm Filter

def slotCap (l : ℕ) (u : ℝ) := ⌊2*((l:ℝ)+2)*u⌋₊
def rounds (u : ℝ) := ⌈13*Real.logb 2 u/growthLog⌉₊
def seed (x : ℝ) := ⌊x⌋₊
def skip (γ : ℝ) (m : ℕ) := ⌊γ*m⌋₊
def limit (C x u : ℝ) := ⌈C*x*u^11⌉₊
def reserve (x u : ℝ) := ⌈3*x*u^9⌉₊
def anchorsMax (x u : ℝ) := ⌈x*u^6⌉₊

structure Frame (γ C β δ : ℝ) (l j m : ℕ) (u x : ℝ) : Prop where
  eq : (m:ℝ) = x*u^12
  log : u = T m
  large : 4 ≤ u
  enough : 4 ≤ x
  room : 8 < γ*u^2
  ratio : 2 ≤ δ*u^2
  gap : 2*(C+1) < u^2
  high : β^(j+1) ≤ u
  index : j ≤ slotCap l u
  small : 4*(20+18*(rounds u:ℝ))*(C+1) ≤ γ*u

variable {c γ C β δ u x : ℝ} {l j m : ℕ}

namespace Frame

lemma pos (f : Frame γ C β δ l j m u x) : 0 < u := by linarith only [f.large]
lemma amount (f : Frame γ C β δ l j m u x) : 0 < x := by linarith only [f.enough]
lemma powers (f : Frame γ C β δ l j m u x) {p q : ℕ} (le : p ≤ q) :
    x*u^p ≤ x*u^q :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [f.large]) le) f.amount.le

lemma many (f : Frame γ C β δ l j m u x) (p : ℕ) : 4 ≤ x*u^p := by
  simpa only [pow_zero,mul_one] using (show 4 ≤ x*u^0 by simpa using f.enough).trans
    (f.powers (Nat.zero_le p))

lemma m_large (f : Frame γ C β δ l j m u x) : 4 ≤ (m:ℝ) := f.eq ▸ f.many 12

lemma ratio_limit (f : Frame γ C β δ l j m u x) :
    u^13 ≤ (3/2:ℝ)^rounds u := by
  have := f.pos
  apply (Real.logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) (by positivity)).mp
  rw [Real.logb_pow, Real.logb_pow, Nat.cast_ofNat]
  exact (div_le_iff₀ growth_pos).mp (Nat.le_ceil _)

lemma range (f : Frame γ C β δ l j m u x) (h : Choice c γ C β δ l j) :
    β^slotCap l u ≤ (m:ℝ)^2 ∧ (m:ℝ)^2 ≤ β^(slotCap l u+1) := by
  have bp : 0 < β := zero_lt_one.trans h.ratio
  have mp : 0 < (m:ℝ) := by linarith only [f.m_large]
  have lp : 0 < (l:ℝ)+2 := by positivity
  have logh := congrArg (Real.logb 2) h.root
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num),Nat.cast_add,Nat.cast_ofNat] at logh
  have up : 0 ≤ 2*((l:ℝ)+2)*u := by have := f.pos; positivity
  have low : (slotCap l u:ℝ) ≤ 2*((l:ℝ)+2)*u := Nat.floor_le up
  have high : 2*((l:ℝ)+2)*u ≤ ((slotCap l u+1:ℕ):ℝ) := by
    rw [Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have logm : Real.logb 2 (m:ℝ) = u := f.log.symm
  constructor
  · apply (Real.logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) (by positivity)).mp
    rw [Real.logb_pow,Real.logb_pow,logm,Nat.cast_ofNat]
    apply le_of_mul_le_mul_left _ lp
    linarith only [low,congrArg (fun z : ℝ => (slotCap l u:ℝ)*z) logh]
  apply (Real.logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) (by positivity)).mp
  rw [Real.logb_pow,Real.logb_pow,logm,Nat.cast_ofNat]
  apply le_of_mul_le_mul_left _ lp
  linarith only [high,congrArg (fun z : ℝ => ((slotCap l u+1:ℕ):ℝ)*z) logh]

end Frame

end
end MultiplicationBudget.ShiftProfiles
