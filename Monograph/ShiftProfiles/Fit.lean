module

public import ShiftProfiles.Approx

@[expose] public section
namespace MultiplicationBudget.ShiftProfiles
open Polynomial CutRanks Variations
noncomputable section

open SecondTerm Filter

variable {c γ C β δ u x : ℝ} {l j m r : ℕ}

namespace Frame

lemma initial (f : Frame γ C β δ l j m u x) (h : Choice c γ C β δ l j) :
    target (x*u^2) β (2*l) ≤ skip γ m := by
  have hx := f.amount
  have ht := f.pos
  have le := pow_le_pow_right₀ h.ratio.le (show 2*l ≤ (l+2)*2 by omega)
  rw [pow_mul β (l+2),h.root] at le
  obtain ⟨one,two,_⟩ := f.skipped h.pos
  unfold target
  linarith only [one,two,f.powers (by decide : 2 ≤ 10),
    mul_le_mul_of_nonneg_left le (show 0 ≤ x*u^2 by positivity)]

lemma ratio_bound (f : Frame γ C β δ l j m u x) (h : Choice c γ C β δ l j) :
    1 ≤ δ*anchorsMax x u ∧ 2*x*u^2 ≤ δ*anchorsMax x u := by
  have hx := f.amount
  have ht := f.pos
  have le := (f.powers (by decide : 4 ≤ 6)).trans f.anchor_size.1
  have high := mul_le_mul_of_nonneg_left le h.tiny.le
  have bound := mul_le_mul_of_nonneg_right f.ratio (show 0 ≤ x*u^2 by positivity)
  constructor <;> linarith only [high,bound,f.many 2]

lemma fitted (f : Frame γ C β δ l j m u x) (h : Choice c γ C β δ l j)
    (hc : c < 1/2) (large : (m:ℝ)^2-c*(m:ℝ)^2/u ≤ r) :
    Targets m r (skip γ m) l (slotCap l u) (reserve x u) (anchorsMax x u)
      (γ*(x*u^11)) (target (x*u^2) β) := by
  have hx := f.amount
  have ht := f.pos
  obtain ⟨great,funds⟩ := f.ratio_bound h
  refine geometric_targets h.ratio.le (by positivity) h.tiny.le h.least h.margin f.funded
    f.reserve_pos h.length f.reserve_room (f.initial h) great ?_
  have upper := mul_le_mul_of_nonneg_left (f.range h).1 (show 0 ≤ x*u^2 by positivity)
  have adequate := mul_le_mul_of_nonneg_left (f.near hc large) (show 0 ≤ x*u^2 by positivity)
  have slack := mul_le_mul_of_nonneg_right funds (show 0 ≤ (r:ℝ)+1 by positivity)
  unfold target
  linarith only [upper,adequate,slack,show 0 ≤ x*u^2 by positivity]

lemma attained (f : Frame γ C β δ l j m u x) (h : Choice c γ C β δ l j) :
    x*((m:ℝ)^2*u) ≤ target (x*u^2) β (slotCap l u-j) := by
  have hx := f.amount
  have ht := f.pos
  have bp := zero_lt_one.trans h.ratio
  have eq : β^(slotCap l u+1) = β^(slotCap l u-j)*β^(j+1) := by
    rw [←pow_add,←Nat.add_assoc,Nat.sub_add_cancel f.index]
  have le := (f.range h).2
  rw [eq] at le
  have high := le.trans (mul_le_mul_of_nonneg_left f.high (by positivity))
  unfold target
  linarith only [mul_le_mul_of_nonneg_left high (show 0 ≤ x*u by positivity)]

theorem parameters (f : Frame γ C β δ l j m u x) (h : Choice c γ C β δ l j)
    (hc : c < 1/2) (hr : r ≤ totalCost m) (large : (m:ℝ)^2-c*(m:ℝ)^2/u ≤ r) :
    Parameters m r (skip γ m) l (slotCap l u-j) (slotCap l u) (reserve x u)
      (anchorsMax x u) (limit C x u) (rounds u) (seed x)
      (γ*(x*u^11)) (target (x*u^2) β) := by
  have hx := f.amount
  have ht := f.pos
  have pos : 0 ≤ (m:ℝ)^2*u := by positivity
  have high := f.attained h
  refine ⟨f.fitted h hc large,f.skip_fit h,(f.limit_size h).1,f.paid h hc hr large,
    f.fits h,?_,?_,f.stop h,Nat.sub_le ..,f.slots h⟩
  · linarith only [f.upper hr,mul_le_mul_of_nonneg_right f.enough pos,high,
      Nat.cast_nonneg (α := ℝ) r]
  exact (mul_le_mul (show (seed x:ℝ) ≤ x from Nat.floor_le hx.le) (f.upper hr)
    (by positivity) hx.le).trans high

end Frame

end
end MultiplicationBudget.ShiftProfiles
