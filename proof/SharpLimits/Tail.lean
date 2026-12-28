module

public import SharpLimits.Mass

@[expose] public section
namespace MultiplicationBudget.SharpLimits
open Packing Packing.Scale Pools CutRanks Variations AlgebraicBoundary Finset
noncomputable section

variable {m h t r k : ℕ}

lemma atom_power (e : Efficient m r h t) :
    4*m^2*2^(t*(2*(pairCount h+1))) ≤ saving h t^pairCount h := by
  have hp := e.param
  have ht := e.cycle
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left e.cap 2))).trans
  rw [show (4:ℕ)=2^2 by decide,steps,rate,saving,←pow_mul,←pow_mul,←pow_add,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [pairCount]
  have cmp : 2+16*h^2*2+2*(4*h+1) ≤ 12*h*(4*h) := by nlinarith
  linarith only [Nat.mul_le_mul_right t cmp,ht]

lemma mass_last (e : Efficient m r h t) (cap : k ≤ m) :
    ((k:ℝ)*2^t)^(2*(pairCount h+1))*atomBound m h t^pairCount h ≤ 1/4 := by
  have pm : 0 < m := by have := e.total;omega
  have good := save_pos h t
  have x : 4*(m:ℝ)^2*2^(t*(2*(pairCount h+1))) ≤ (saving h t:ℝ)^pairCount h := by
    exact_mod_cast atom_power e
  have id : ((m:ℝ)*2^t)^(2*(pairCount h+1)) =
      (m:ℝ)^2*2^(t*(2*(pairCount h+1))) * ((m:ℝ)^2)^pairCount h := by
    rw [mul_pow,←pow_mul,pow_mul (m:ℝ) 2,pow_succ]
    ring
  apply le_trans (show ((k:ℝ)*2^t)^(2*(pairCount h+1))*atomBound m h t^pairCount h ≤
      ((m:ℝ)*2^t)^(2*(pairCount h+1))*atomBound m h t^pairCount h from
      mul_le_mul_of_nonneg_right (by gcongr) (by unfold atomBound; positivity))
  rw [id,atomBound,div_pow,one_pow,mul_pow]
  field_simp
  linarith only [x]

lemma mass_ok (e : Efficient m r h t) (cap : k ≤ m) :
    2*(2^t * lowBound h t) +
      ((k:ℝ)*2^t)^(2*(pairCount h+1))*atomBound m h t^pairCount h < 1 := by
  linarith only [mass_first e.param e.cycle,mass_last e cap]

end
end MultiplicationBudget.SharpLimits
