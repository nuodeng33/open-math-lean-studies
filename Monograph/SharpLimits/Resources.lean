module

public import SharpLimits.Margins

@[expose] public section
namespace MultiplicationBudget.SharpLimits
open Packing Packing.Scale Pools CutRanks Variations AlgebraicBoundary Finset
noncomputable section

variable {m h R j q z t r : ℕ}

structure Resources (m r h R j q t z : ℕ) : Prop where
  ctrl : Control R (width R j q z) (3^q*z) (allowance m h t) (tests h j q)
    (initialBound m h) (factor h t)
  slots : 4*(4*width R j q z) ≤ 3*first m h
  fits : 2*(3^q*z) ≤ first m h
  cap : 2*(3^q*z) ≤ m
  growth : (totalCost m-r)*(1+3*(pairCount h+1)) < (3^q*z)^2
  deep : budget h*t ≤ 2^(j+q)
  time : 128*2^q ≤ t

theorem resources (wide : 8 ≤ R) (init : 256*budget h ≤ 2^j)
    (e : Efficient m r h t) (le : r ≤ totalCost m) (hm : 2^steps h t ≤ 2^rate h*m)
    (big : Large h R j t) :
    Resources m r h R j (layers t) t (minWidth h R j (layers t) m) := by
  let q := layers t
  let z := minWidth h R j q m
  have hr : 0 < R := by omega
  have pm : 0 < m := by have := e.total; omega
  have ht : 2^q ≤ t := by have : 128*2^q ≤ t := (layer_bounds big.time).1; omega
  have seed : factor h t^2*(2*tests h j q)*R ≤ z := big.seed m hm
  have hz : 0 < z := lt_of_lt_of_le (by
    have := tests_pos h j q
    have := factor_pos h t
    positivity) seed
  have lower : z ≤ 3^q*z := Nat.le_mul_of_pos_left _ (by positivity)
  have fit : 32*h*width R j q z ≤ m := room_width h R j q m
  have bound := maximal_width e.ph hr (show z = minWidth h R j q m from rfl) hz
  have fee := admission_margin ht bound (fee_time e.ph m t) big.easy
  obtain ⟨jobs,terminal,small⟩ := minimum_slots e.ph hr fit
  refine ⟨⟨wide,hz.trans_le lower,fee,?_,?_,?_⟩,jobs,terminal,small,
    exclusion_margin ht bound (gap_time e le) big.many (by positivity),deep_enough big.time init,
    (layer_bounds big.time).1⟩
  · unfold initialBound; positivity
  · rw [initialBound,←mul_div_assoc,div_le_iff₀ (by positivity),one_mul,mul_comm]
    exact_mod_cast fit
  exact_mod_cast seed.trans lower

lemma cost_end {c : ℝ} (time : 128*2^q ≤ t) (cp : 1 ≤ c)
    (loss : 32*c ≤ (64:ℝ)^(2^q)) : 8*8^2*c^4 ≤ 2^t := by
  calc
    _ ≤ (32*c)^4 := by nlinarith only [show 0 ≤ c^4 by positivity]
    _ ≤ ((64:ℝ)^(2^q))^4 := pow_le_pow_left₀ (by positivity) loss _
    _ = (2:ℝ)^(24*2^q) := by
      rw [show (64:ℝ) = 2^6 by norm_num,←pow_mul,←pow_mul]
      congr 1
      ring
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

end
end MultiplicationBudget.SharpLimits
