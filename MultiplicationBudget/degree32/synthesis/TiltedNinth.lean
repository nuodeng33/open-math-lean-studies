import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Tactic

namespace MF25.TiltedNinth

/-- Tilt Y9=Y10+c at a pole of Y10. The ninth residual's valuation
bounds the pole order, with an even index whenever the residual is a unit. -/
theorem tilted_order {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ))
    (ρ Y c H m : K) (d e : ℤ) (he : 0 < e)
    (hρ : v ρ = (d : WithTop ℤ)) (hY : v Y = ((-e : ℤ) : WithTop ℤ))
    (hc : 0 ≤ v c) (hH : v H=0) (eqn : ρ^10*(Y+c)=H*m) :
    v m = ((10*d-e : ℤ) : WithTop ℤ) := by
  have hy : v Y < v c := by
    rw [hY]
    exact lt_of_lt_of_le (by exact_mod_cast (neg_lt_zero.mpr he)) hc
  have h := congrArg v eqn
  rw [v.map_mul,v.map_mul,v.map_pow,hρ,v.map_add_eq_of_lt_left hy,hY,hH,zero_add] at h
  simpa only [← WithTop.coe_nsmul, ← WithTop.coe_add, nsmul_eq_mul, sub_eq_add_neg] using h.symm

theorem unit_even (d e : ℤ) (h : 10*d-e=0) : Even e := by
  exact ⟨5*d, by omega⟩

theorem tenth_reduces_to_zero (d e : ℤ) (hd : 0<d) (h : 0≤10*d-e) :
    0<11*d-e := by omega

/-- The four-power model forces a quadratic field or loses all of its
degree-eight, four and zero terms. This uses only two normalized rows. -/
theorem quartic_alternative {K : Type*} [Field K] [CharZero K] (p r b : K)
    (u : p^4-6*p^2*r+4*p*b+3*r^2=0)
    (v : 2*p^3-3*p*r+b=0) :
    (p=0 ∧ r=0 ∧ b=0) ∨ (p≠0 ∧ (3*(r/p^2+1))^2=30) := by
  by_cases hp : p=0
  · subst p
    have product : (3:K)*r^2=0 := by simpa using u
    have hr : r^2=0 := (mul_eq_zero.mp product).resolve_left (by norm_num)
    have hr₀ : r=0 := pow_eq_zero hr
    exact Or.inl ⟨rfl,hr₀,by simpa using v⟩
  · apply Or.inr
    refine ⟨hp,?_⟩
    field_simp
    linear_combination 3*u-12*p*v

#print axioms quartic_alternative
#print axioms tilted_order
#print axioms unit_even
#print axioms tenth_reduces_to_zero
end MF25.TiltedNinth
