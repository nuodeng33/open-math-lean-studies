import FirstPoleRescale

/-! Uniform two-column estimate. A unit minor of the cubic and linear
columns bounds both quotient parameters in the original valuation. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
noncomputable section
set_option maxHeartbeats 1050000
set_option maxRecDepth 20000

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ)

structure Line (x u a b : K) : Prop where
  coefficient : v a≤1
  slope : v b≤1
  estimate : v (x^3*a+b*u)≤max 1 ((v x)^2)

theorem make_line {x u a b r f g m : K} (ha : v a≤1) (hb : v b≤1)
    (hr : v r≤1) (hf : v f≤1) (hg : v g≤1) (hm : v m≤1)
    (e : 0=r+x*f+x^2*g+x^3*a+b*u-x*m) : Line v x u a b := by
  let q := max 1 ((v x)^2)
  have hx : v x≤q := by
    rcases le_total (v x) 1 with h|h
    · exact h.trans (le_max_left _ _)
    · exact (le_self_pow₀ h (by decide : (2:ℕ)≠0)).trans (le_max_right _ _)
  have product {z t : K} (hz : v z≤q) (ht : v t≤1) : v (z*t)≤q := by
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le ht).trans hz
  have sq : v (x^2)≤q := by rw [map_pow];exact le_max_right _ _
  refine ⟨ha,hb,?_⟩
  rw [show x^3*a+b*u=x*m-(r+x*f+x^2*g) by linear_combination -e]
  exact v.map_sub_le (product hx hm)
    (v.map_add_le (v.map_add_le (hr.trans (le_max_left _ _)) (product hx hf)) (product sq hg))

variable {v} {x u a b c d : K}

theorem Line.bound (h : Line v x u a b) (g : Line v x u c d)
    (hd : v (a*d-b*c)=1) : v x≤1 ∧ v u≤1 := by
  let q := max 1 ((v x)^2)
  have left {s t : K} (hs : v s≤q) (ht : v t≤1) : v (s*t)≤q := by
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le ht).trans hs
  have hx : v (x^3*(a*d-b*c))≤q := by
    rw [show x^3*(a*d-b*c)=(x^3*a+b*u)*d-(x^3*c+d*u)*b by ring]
    exact v.map_sub_le (left h.estimate g.slope) (left g.estimate h.slope)
  have hu : v (u*(a*d-b*c))≤q := by
    rw [show u*(a*d-b*c)=(x^3*c+d*u)*a-(x^3*a+b*u)*c by ring]
    exact v.map_sub_le (left g.estimate h.coefficient) (left h.estimate g.coefficient)
  rw [map_mul,hd,mul_one,map_pow] at hx
  rw [map_mul,hd,mul_one] at hu
  have small : v x≤1 := by
    by_contra! h'
    have h2 : 1<(v x)^2 := one_lt_pow₀ h' (by decide)
    have lt : (v x)^2<(v x)^3 := by
      have e := mul_lt_mul_of_pos_left h' (zero_lt_one.trans h2)
      rwa [mul_one,←pow_succ] at e
    exact (not_lt_of_ge hx) ((max_eq_right h2.le).trans_lt lt)
  exact ⟨small,hu.trans (max_le le_rfl (pow_le_one₀ zero_le small))⟩

#print axioms make_line
#print axioms Line.bound
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
