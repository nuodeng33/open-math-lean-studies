import OrbitZeroRows

/-! Two scalar tests in the unnormalized coefficient vectors.
The degree-six condition for A is strict. The degree-eight condition
for S includes targets on the discriminant. -/

namespace MF25.OrbitZero
open Polynomial StructureCompetition.PrefixFamilies
open scoped Polynomial
noncomputable section

set_option maxHeartbeats 800000

def signSix (x : VectorAt 6) : ℝ := 12*x 6*x 4 - 5*(x 5)^2
def signEight (x : VectorAt 8) : ℝ := 49*(x 7)^2-112*x 8*x 6

theorem A_iff {x : VectorAt 6} (hx : x ∈ domain 6) :
    x ∈ image A 6 ↔ signSix x < 0 := by
  have nz : x 6 ≠ 0 := hx
  rw [possible hx]
  constructor
  · rintro ⟨a,b,ha,_,h4,h5,_⟩
    rw [row65 hx] at h5
    rw [row64 hx,row66 hx] at h4
    have v : x 5 = -6*x 6*b := by
      have h := (mul_eq_zero.mp h5).resolve_left (pow_ne_zero _ ha)
      linarith
    have u : x 4+5*x 5*b+15*x 6*b^2 = -2*a^2*x 6 := by
      apply mul_left_cancel₀ (pow_ne_zero 4 ha)
      linear_combination h4
    have hs : signSix x = -24*a^2*(x 6)^2 := by
      unfold signSix
      rw [v] at u ⊢
      linear_combination 12*x 6*u
    rw [hs]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_ne_zero ha))
      (sq_pos_of_ne_zero nz)
  intro h
  let b := -x 5/(6*x 6)
  let u := -signSix x/(24*(x 6)^2)
  have hu : 0 < u := div_pos (neg_pos.mpr h)
    (mul_pos (by norm_num) (sq_pos_of_ne_zero nz))
  let a := Real.sqrt u
  have ha : a ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
  have av : a^2 = u := Real.sq_sqrt hu.le
  have d := (degree_move (polynomial x) ha b).trans (polynomial_degree hx).1
  refine ⟨a,b,ha,by omega,?_,?_,coeff_eq_zero_of_natDegree_lt (by omega)⟩
  · rw [row64 hx,row66 hx]
    have e : x 4+5*x 5*b+15*x 6*b^2 = -2*a^2*x 6 := by
      rw [av]
      unfold b u signSix
      field_simp
      ring
    rw [e]
    ring
  rw [row65 hx]
  have e : x 5+6*x 6*b = 0 := by unfold b;field_simp;ring
  rw [e,mul_zero]

theorem S_iff {x : VectorAt 8} (hx : x ∈ domain 8) :
    x ∈ image S 8 ↔ 0 ≤ signEight x := by
  have nz : x 8 ≠ 0 := hx
  rw [possible hx]
  constructor
  · rintro ⟨a,b,ha,_,h6,_,_⟩
    rw [row86 hx] at h6
    have e := (mul_eq_zero.mp h6).resolve_left (pow_ne_zero _ ha)
    have h : signEight x = (56*x 8*b+7*x 7)^2 := by
      unfold signEight
      linear_combination -112*x 8*e
    rw [h]
    exact sq_nonneg _
  intro h
  let s := Real.sqrt (signEight x)
  let b := (s-7*x 7)/(56*x 8)
  have d := (degree_move (polynomial x) one_ne_zero b).trans (polynomial_degree hx).1
  refine ⟨1,b,one_ne_zero,by omega,?_,coeff_eq_zero_of_natDegree_lt (by omega),
    coeff_eq_zero_of_natDegree_lt (by omega)⟩
  have e : s^2 = signEight x := Real.sq_sqrt h
  have q : 56*x 8*b+7*x 7=s := by unfold b;field_simp;ring
  have u : x 6+7*x 7*b+28*x 8*b^2=0 := by
    apply mul_left_cancel₀ (show 112*x 8 ≠ 0 from mul_ne_zero (by norm_num) nz)
    rw [←q] at e
    unfold signEight at e
    linear_combination e
  rw [row86 hx,u,mul_zero]

#print axioms A_iff
#print axioms S_iff

end
end MF25.OrbitZero
