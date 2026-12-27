import FirstPoleWideTop

/-! If either independent shift outruns the fourth slot, only the quadratic one can do so. Its linear partner already satisfies the original odd bound. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {u : Γ}
variable {T V W L P O : K[X]} {t c s r : K}

namespace Top
variable (h : Top T V W L P O t c s r) (a : Integral v u T V W L P O)

include h a in
theorem first_odd (two : v 2=1) (hs : 1<v s) (lt : v t≤v s) (lc : v c≤v s) :
    v r≤u := by
  let e := P.coeff 11
  have he : v e≤u := (a.p 11).2 (by decide)
  have sm {x y : K} (hx : v x≤v s) (hy : v y≤u) : v (x*y)≤v s*u := by
    rw [map_mul]
    exact mul_le_mul hx hy zero_le zero_le
  have sb {y : K} (hy : v y≤1) : v (e*y)≤u := by
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le hy).trans he
  have eq : 2*(s*r)=t*(P.coeff 7-e*V.coeff 4)-O.coeff 11-s*(e*W.coeff 2)+c*e := by
    obtain ⟨b,_⟩ := h
    unfold e
    linear_combination -b
  have b : v (2*(s*r))≤v s*u := by
    rw [eq]
    exact v.map_add_le (v.map_sub_le (v.map_sub_le
      (sm lt (v.map_sub_le ((a.p 7).2 (by decide)) (sb (a.v0 4).1)))
      (((a.o 11).2 (by decide)).trans (le_mul_of_one_le_left zero_le hs.le)))
      (sm le_rfl (sb (a.w 2).1))) (sm lc he)
  rw [map_mul,two,one_mul,map_mul] at b
  exact (mul_le_mul_iff_right₀ (zero_lt_one.trans hs)).mp b

include h a in
theorem sharp (up : 0<u) (two : v 2=1) (ht : 1<v t) (large : v t<size v s r) :
    v t<v s ∧ v r≤u ∧ v c≤v s ∧ v (2*c-W.coeff 2*s)≤v t ∧ v (W.coeff 1)<u := by
  let z := t⁻¹
  have tp := zero_lt_one.trans ht
  have tn : t≠0 := v.ne_zero_iff.mp tp.ne'
  have zt : v z*v t=1 := by rw [←map_mul,inv_mul_cancel₀ tn,map_one]
  have zp : 0<v z := pos_of_ne_zero (v.ne_zero_iff.mpr (inv_ne_zero tn))
  have zu : v z≤1 := by rw [show z=t⁻¹ from rfl,map_inv₀];exact (inv_lt_one_of_one_lt₀ ht).le
  have z0 : v (z*t)≤1 := by rw [map_mul,zt]
  have zs : 1<size v (z*s) (z*r) := by
    rw [size,map_mul,map_mul,←zt]
    rcases lt_max_iff.mp large with q|q
    · exact lt_of_lt_of_le (mul_lt_mul_of_pos_left q zp) (le_max_left _ _)
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left q zp) (le_max_right _ _)
  obtain ⟨j,_,b,d,k⟩ := (h.scaled z).first_bounds (a.scaled zu) two z0 zs
  rw [map_mul,←zt] at j
  have q : v t<v s := (mul_lt_mul_iff_right₀ zp).mp j
  rw [map_mul,map_mul] at b
  have lc := (mul_le_mul_iff_right₀ zp).mp b
  refine ⟨q,h.first_odd a two (ht.trans q) q.le lc,lc,?_,?_⟩
  · rw [show 2*(z*c)-W.coeff 2*(z*s)=z*(2*c-W.coeff 2*s) by ring,map_mul,←zt] at d
    exact (mul_le_mul_iff_right₀ zp).mp d
  rw [map_mul,map_mul] at k
  by_contra! ge
  have lu : u≤v (W.coeff 1) := ge
  have pos : 0<v (W.coeff 1) := up.trans_le ge
  have big := mul_lt_mul_of_pos_right j pos
  rw [zt,one_mul] at big
  exact (not_lt_of_ge k) (lu.trans_lt big)

#print axioms first_odd
#print axioms sharp
end Top
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
