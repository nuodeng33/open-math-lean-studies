module

public import SharpLimits.Resources

@[expose] public section
namespace MultiplicationBudget.SharpLimits
open Packing Packing.Scale Pools CutRanks Variations AlgebraicBoundary Finset
noncomputable section

def lowBound (h t : ℕ) := (8:ℝ)/saving h t

variable {m h t r : ℕ}

lemma save_pos (h t : ℕ) : 0 < saving h t := by unfold saving; positivity

lemma mass_scale (pm : 0 < m) (le : r ≤ totalCost m) :
    ((r:ℝ)+1)*atomBound m h t ≤ lowBound h t := by
  have h1 : r+1 ≤ 8*m^2 := by
    unfold totalCost at le
    nlinarith
  have good := save_pos h t
  rw [lowBound,atomBound]
  field_simp
  rw [mul_comm]
  exact_mod_cast h1

lemma mass_low (hp : 12 ≤ h) :
    1 ≤ lowBound h t * (factor h t:ℝ)^4 := by
  have le : saving h t ≤ factor h t ^ 4 := by
    rw [saving,factor,←pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    exact (Nat.mul_le_mul_right t (show 12*h ≤ 5*h^2*4 by nlinarith)).trans_eq (by ring)
  have good := save_pos h t
  rw [lowBound]
  field_simp
  exact_mod_cast (show saving h t ≤ 8*factor h t^4 by omega)

lemma mass_diff (e : Efficient m r h t) :
    1 ≤ atomBound m h t * (factor h t:ℝ)^8 := by
  have le : m^2*saving h t ≤ factor h t^8 := by
    apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left e.cap 2)).trans
    rw [saving,factor,steps,rate,←pow_mul,←pow_mul,←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have param := e.param
    have hi : 16*h^2*2+12*h ≤ 5*h^2*8 := by nlinarith
    convert Nat.mul_le_mul_right t hi using 1 <;> ring
  have good := save_pos h t
  have pm : 0 < m := by have := e.total;omega
  rw [atomBound]
  field_simp
  exact_mod_cast le

lemma mass_first (hp : 12 ≤ h) (ht : 0 < t) :
    2*(2^t * lowBound h t) ≤ 1/4 := by
  have bound : 64*2^t ≤ saving h t := by
    rw [show (64:ℕ) = 2^6 by decide,←pow_add,saving]
    apply Nat.pow_le_pow_right (by decide)
    have := Nat.mul_le_mul_right t (show 7 ≤ 12*h by omega)
    omega
  have good := save_pos h t
  rw [lowBound]
  field_simp
  have b : 64*(2:ℝ)^t ≤ saving h t := by exact_mod_cast bound
  linarith only [b]

end
end MultiplicationBudget.SharpLimits
