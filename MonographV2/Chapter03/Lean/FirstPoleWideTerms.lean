import FirstPoleWideOdd

/-! The fifth slot determines the first correction. The seventh slot couples it to the quadratic scale. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

variable {A : ValuationSubring K}
variable {s t τ w V B R S G : K}

theorem fifth_balance {F b : ResidueField A}
    (hn : τ≠0) (ht : 1<A.valuation t) (hs : A.valuation t < A.valuation s)
    (hu : A.valuation (t^2/s)≤1) (hsw : A.valuation (s*w)≤A.valuation τ)
    (hw : reads A (w/τ) 0) (hb : reads A (B/τ) b)
    (hv : A.valuation V≤1) (hr : A.valuation (R/τ)≤1)
    (hS : reads A (S/τ) (2*F*b))
    (e : G+w*V=(t/s)^2*R+t/s*S-(t^2/s)*(t/s*(2*w-B))) :
    reads A (G/τ/(t/s)) (2*F*b+red A (t^2/s)*b) := by
  have sp := zero_lt_one.trans (ht.trans hs)
  have zn : t/s≠0 :=
    div_ne_zero (A.valuation.ne_zero_iff.mp (zero_lt_one.trans ht).ne')
      (A.valuation.ne_zero_iff.mp sp.ne')
  have hz : A.valuation (t/s)<1 := by rw [map_div₀];exact (div_lt_one₀ sp).mpr hs
  have j : reads A ((2*w-B)/τ) (-b) := by
    rw [sub_div,mul_div_assoc]
    simpa only [mul_zero,zero_sub] using hw.twice.sub hb
  have z : A.valuation ((0:K)/(t/s))<1 := by rw [zero_div,map_zero];exact zero_lt_one
  have rel : G/τ+w/τ*V=(t/s)^2*(R/τ)+t/s*(S/τ-0)-
      (t^2/s)*(t/s*((2*w-B)/τ)+0) := by
    rw [show G/τ+w/τ*V=(G+w*V)/τ by ring,e]
    ring
  have x := odd_slot hz zn hu hv hr hS.1 j.1 (show A.valuation 0≤1 by rw [map_zero];exact zero_le)
    (small_linear ht hn hsw) z rel
  rw [hS.2,red_zero,j.2,sub_zero,mul_neg,sub_neg_eq_add] at x
  exact x

theorem seventh_balance [CharZero (ResidueField A)] {F b : ResidueField A}
    (hn : τ≠0) (sn : s≠0) (hv : A.valuation V≤1)
    (hu : A.valuation (t^2/s)≤1) (hsw : A.valuation (s*w/τ)<1)
    (hr : reads A (R/τ) 0)
    (hS : reads A (t*S/τ)
      (red A (t^2/s)*(F*b-2*(2*F*b+red A (t^2/s)*b))))
    (e : w*V=(t/s)^2*R+t/s*S)
    (hf : F= -3*red A (t^2/s)) (hb : b≠0) : F=0 := by
  have y : s*w/τ*V=t^2/s*(R/τ)+t*S/τ := by
    rw [show s*w/τ*V=s/τ*(w*V) by ring,e]
    field_simp
  have m := (((reads.of_le hu).mul hr).add hS).2
  rw [←y,((reads.of_lt hsw).mul (reads.of_le hv)).2,mul_zero,zero_mul,zero_add] at m
  rw [hf] at m ⊢
  have r : (7:ResidueField A)*red A (t^2/s)^2*b=0 := by linear_combination -m
  have o := (mul_eq_zero.mp ((mul_eq_zero.mp r).resolve_right hb)).resolve_left (by norm_num)
  rw [eq_zero_of_pow_eq_zero o,mul_zero]

#print axioms fifth_balance
#print axioms seventh_balance
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
