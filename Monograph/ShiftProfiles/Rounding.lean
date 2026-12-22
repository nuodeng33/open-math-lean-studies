module

public import ShiftProfiles.Eventually

@[expose] public section
namespace MultiplicationBudget.ShiftProfiles
open Polynomial CutRanks Variations
noncomputable section

open SecondTerm Filter

variable {c γ C β δ u x : ℝ} {l j m : ℕ}

namespace Frame

lemma skipped (f : Frame γ C β δ l j m u x) (gp : 0 < γ) :
    4*x*u^10 ≤ γ*m/2 ∧ γ*m/2 ≤ skip γ m ∧ (skip γ m:ℝ) ≤ γ*m := by
  have hx := f.amount
  have ht := f.pos
  have lower : 4*x*u^10 ≤ γ*m/2 := by
    rw [f.eq]
    linarith only [mul_lt_mul_of_pos_right f.room (show 0 < x*u^10 by positivity)]
  refine ⟨lower,?_,Nat.floor_le (by positivity)⟩
  have bound : γ*m < (skip γ m:ℝ)+1 := Nat.lt_floor_add_one _
  linarith only [bound,lower,f.many 10]

lemma skip_fit (f : Frame γ C β δ l j m u x) (h : Choice c γ C β δ l j) :
    4*skip γ m ≤ m := by
  have bound := (f.skipped h.pos).2.2
  have room := mul_le_mul_of_nonneg_right h.small.le (Nat.cast_nonneg (α := ℝ) m)
  have : 4*(skip γ m:ℝ) ≤ m := by linarith only [room,bound,f.m_large]
  exact_mod_cast this

lemma reserve_size (f : Frame γ C β δ l j m u x) :
    3*x*u^9 ≤ reserve x u ∧ (reserve x u:ℝ) ≤ 4*x*u^9 ∧ (reserve x u:ℝ) ≤ m := by
  have hx := f.amount
  have ht := f.pos
  have bound : (reserve x u:ℝ) < 3*x*u^9+1 := Nat.ceil_lt_add_one (by positivity)
  have upper : (reserve x u:ℝ) ≤ 4*x*u^9 := by linarith only [bound,f.many 9]
  refine ⟨Nat.le_ceil _,upper,upper.trans ?_⟩
  rw [f.eq]
  linarith only [f.powers (by decide : 10 ≤ 12),
    mul_le_mul_of_nonneg_right f.large (show 0 ≤ x*u^9 by positivity)]

lemma reserve_pos (f : Frame γ C β δ l j m u x) : 0 < reserve x u := by
  have : 0 < (reserve x u:ℝ) := by linarith only [f.reserve_size.1,f.many 9]
  exact_mod_cast this

lemma reserve_room (f : Frame γ C β δ l j m u x) :
    (2:ℝ)*reserve x u < γ*(x*u^11) := by
  have hx := f.amount
  have ht := f.pos
  linarith only [f.reserve_size.2.1,
    mul_lt_mul_of_pos_right f.room (show 0 < x*u^9 by positivity)]

lemma anchor_size (f : Frame γ C β δ l j m u x) :
    x*u^6 ≤ anchorsMax x u ∧ (anchorsMax x u:ℝ) ≤ 2*x*u^6 := by
  have bound : (anchorsMax x u:ℝ) < x*u^6+1 :=
    Nat.ceil_lt_add_one (by linarith only [f.many 6])
  exact ⟨Nat.le_ceil _,by linarith only [bound,f.many 6]⟩

lemma funded (f : Frame γ C β δ l j m u x) :
    anchorsMax x u * (m+2+reserve x u) ≤ reserve x u * reserve x u := by
  have hx := f.amount
  have ht := f.pos
  have upper : (m:ℝ)+2+reserve x u ≤ 3*m := by linarith only [f.m_large,f.reserve_size.2.2]
  have le := mul_le_mul f.anchor_size.2 upper (by positivity) (by positivity)
  rw [f.eq] at le
  have bound := sq_le_sq₀ (by positivity : 0 ≤ 3*x*u^9)
    (by positivity : 0 ≤ (reserve x u:ℝ)) |>.mpr f.reserve_size.1
  have total : (anchorsMax x u:ℝ) * (m+2+(reserve x u:ℝ)) ≤
      (reserve x u:ℝ)*reserve x u := by
    rw [f.eq]
    linarith only [le,bound,sq_nonneg (x*u^9)]
  exact_mod_cast total

end Frame

end
end MultiplicationBudget.ShiftProfiles
