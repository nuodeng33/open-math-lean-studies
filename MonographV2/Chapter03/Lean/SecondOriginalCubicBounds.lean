import SecondOriginalPoleBounds

namespace MultiplicationBudget.BRowBridge
noncomputable section
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
set_option maxHeartbeats 700000

theorem shift_leading_cubic (V : Valuation K Γ) (x a b c w : K)
    (ha : V a ≤ 1) (hb : V b ≤ 1) (hc : V c ≤ 1)
    (hw : V (w+1) < 1) (h8 : V (8:K)=1) (hx : 1<V x) :
    V (a+b*x+c*x^2+(-8*w)*x^3) = (V x)^3 := by
  have hw1 : V w=1 := by
    have h := V.map_sub_eq_of_lt_right (show V (w+1) < V 1 by rw [map_one];exact hw)
    rwa [add_sub_cancel_right,map_one] at h
  exact shift_cubic_pole V x a b c (-8*w) hx ha hb hc (by rw [map_mul,V.map_neg,h8,hw1,mul_one])

theorem shift_cubic_bound (V : Valuation K Γ) (x a b c d : K) (t : Γ)
    (ha : V a ≤ t) (hb : V b ≤ t) (hc : V c ≤ t) (hd : V d ≤ t) :
    V (a+b*x+c*x^2+d*x^3) ≤ t * (max 1 (V x))^3 := by
  let M := max 1 (V x)
  have hM : 1 ≤ M := le_max_left _ _
  have hm (r : ℕ) (hr : r≤3) (z : K) (hz : V z ≤ t) :
      V (z*x^r) ≤ t*M^3 := by
    rw [map_mul,map_pow]
    have hxr : (V x)^r ≤ M^r := pow_le_pow_left₀ zero_le (le_max_right _ _) r
    exact mul_le_mul hz (hxr.trans (pow_le_pow_right₀ hM hr)) zero_le zero_le
  have h0 := hm 0 (by decide) a ha
  have h1 := hm 1 (by decide) b hb
  rw [pow_zero,mul_one] at h0
  rw [pow_one] at h1
  exact V.map_add_le (V.map_add_le (V.map_add_le h0 h1)
    (hm 2 (by decide) c hc)) (hm 3 le_rfl d hd)

#print axioms shift_leading_cubic
#print axioms shift_cubic_bound
end
end MultiplicationBudget.BRowBridge
