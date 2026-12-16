import MAISO4Gradient
/-! # A uniform quadratic remainder even at q=0
A divided-difference identity avoids differentiating the changing integration domain. -/
open scoped BigOperators Classical Topology
open Filter Set MeasureTheory
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform

def rem (a g b u v w x y z : ℝ) :=
  let s := g+b
  let t := v+w
  let h := y+z
  let n₂ := (a+1)*h^2*(t^2+2*t*s+3*s^2)+x*h*(t^3+t^2*s+t*s^2+s^3)
  let d₂ := x^2*v+2*a*x*y
  let d₁ := x*(u+a)*v+a^2*y
  let e := (a+1)*s^4/(a^2*g)
  let e₁ := (x*s^4+4*(a+1)*s^3*h-(2*a*x*g+a^2*y)*e)/(a^2*g)
  x^2/3+x*z+z^2+x*y/2+y*z+y^2/3+(n₂-d₂*e-d₁*e₁)/(12*u^2*v)

private theorem fraction (a g b u v w x y z r : ℝ)
    (ha : 0 < a) (hg : g < 0) (hu : 0 < u) (hv : v < 0)
    (he : u = a+r*x) (hf : v = g+r*y) (hh : w = b+r*z) :
    let s := g+b
    let t := v+w
    let h := y+z
    let n₂ := (a+1)*h^2*(t^2+2*t*s+3*s^2)+x*h*(t^3+t^2*s+t*s^2+s^3)
    let d₂ := x^2*v+2*a*x*y
    let d₁ := x*(u+a)*v+a^2*y
    let e := (a+1)*s^4/(a^2*g)
    let e₁ := (x*s^4+4*(a+1)*s^3*h-(2*a*x*g+a^2*y)*e)/(a^2*g)
    (u+1)*t^4/(u^2*v) = e+r*e₁+r^2*(n₂-d₂*e-d₁*e₁)/(u^2*v) := by
  intro s t h n₂ d₂ d₁ e e₁
  have hE : e*(a^2*g) = (a+1)*s^4 := div_mul_cancel₀ _ (mul_ne_zero (by positivity) hg.ne)
  have hD : e₁*(a^2*g) = x*s^4+4*(a+1)*s^3*h-(2*a*x*g+a^2*y)*e :=
    div_mul_cancel₀ _ (mul_ne_zero (by positivity) hg.ne)
  have hN : (u+1)*t^4 = (a+1)*s^4 + r*(x*s^4+4*(a+1)*s^3*h)+r^2*n₂ := by
    have ht : t = s+r*h := by dsimp [t,s,h]; rw [hf,hh];ring
    unfold n₂
    rw [ht,he]
    ring
  have h₁ : u^2*v = a^2*g+r*d₁ := by unfold d₁;rw [he,hf];ring
  have h₂ : u^2*v = a^2*g+r*(2*a*x*g+a^2*y)+r^2*d₂ := by unfold d₂;rw [he,hf];ring
  have hn := mul_ne_zero (pow_ne_zero 2 hu.ne') hv.ne
  apply (div_eq_iff hn).mpr
  conv_rhs => rw [add_mul,div_mul_cancel₀ _ hn,add_mul, mul_assoc r e₁]
  rw [hN]
  nth_rw 1 [h₂]
  rw [h₁]
  linear_combination -hE - r*hD

def dN (a g b x y z : ℝ) :=
  (x*(g+b)^4+4*(a+1)*(g+b)^3*(y+z)-
    (2*a*x*g+a^2*y)*((a+1)*(g+b)^4/(a^2*g)))/(a^2*g)

private theorem linear_term (a g b x y z : ℝ) (ha : 0 < a) (hg : g < 0) :
    va a g b*x+vg a g b*y+vb a g b*z =
    (2*(a-1)/3+b+g/2)*x+((a-1)/2+b+2*g/3)*y+(a+2*b+g-1)*z+
    dN a g b x y z/12 := by
  unfold va vg vb J dN
  field_simp [hg.ne]
  ring

set_option maxHeartbeats 400000 in
theorem v0_rem (a g b u v w x y z r : ℝ)
    (ha : 0 < a) (hg : g < 0) (hu : 0 < u) (hv : v < 0)
    (he : u = a+r*x) (hf : v = g+r*y) (hh : w = b+r*z) :
    v0 u v w = v0 a g b + va a g b*(u-a)+vg a g b*(v-g)+vb a g b*(w-b)+
      r^2*rem a g b u v w x y z := by
  have hc := fraction a g b u v w x y z r ha hg hu hv he hf hh
  let e := (a+1)*(g+b)^4/(a^2*g)
  let m := (a+1)*(y+z)^2*((v+w)^2+2*(v+w)*(g+b)+3*(g+b)^2)+
      x*(y+z)*((v+w)^3+(v+w)^2*(g+b)+(v+w)*(g+b)^2+(g+b)^3)-
      (x^2*v+2*a*x*y)*e-(x*(u+a)*v+a^2*y)*dN a g b x y z
  change (u+1)*(v+w)^4/(u^2*v) = e + r*dN a g b x y z + r^2*m/(u^2*v) at hc
  have ht (a g b : ℝ) : J a * (g+b)^4/(4*g) =
      ((a+1)*(g+b)^4/(a^2*g))/12 := by unfold J;ring
  have hl : va a g b*(u-a)+vg a g b*(v-g)+vb a g b*(w-b) =
      r*((2*(a-1)/3+b+g/2)*x+((a-1)/2+b+2*g/3)*y+(a+2*b+g-1)*z+dN a g b x y z/12) := by
    rw [←linear_term a g b x y z ha hg,he,hf,hh]
    ring
  have hk : rem a g b u v w x y z =
      x^2/3+x*z+z^2+x*y/2+y*z+y^2/3+m/(12*u^2*v) := rfl
  unfold v0 base
  rw [ht,ht,hc,hk]
  have he' : (a+1)*(g+b)^4/(a^2*g) = e := rfl
  rw [he']
  have hm : r^2*m/(u^2*v) = 12*(r^2*(m/(12*u^2*v))) := by ring
  rw [hm]
  generalize m/(12*u^2*v) = M
  rw [he,hf,hh] at hl ⊢
  linear_combination -hl

#print axioms v0_rem

def Shell (a g b : ℝ) : Prop := (a,g,b) ∈
  Icc ((1:ℝ)/2,-2,-1) (2,-1/2,1)

def Deviation (a g b u v w : ℝ) := (u-a)^2+(v-g)^2+(w-b)^2

theorem rem_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a g b u v w x y z : ℝ, Shell a g b → Shell u v w →
      |x| ≤ 1 → |y| ≤ 1 → |z| ≤ 1 → |rem a g b u v w x y z| ≤ K := by
  let t : Set (ℝ × ℝ × ℝ) := Icc ((1:ℝ)/2,-2,-1) (2,-1/2,1)
  let s : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) := t ×ˢ t ×ˢ Icc ((-1:ℝ),-1,-1) (1,1,1)
  let f := fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
    |rem p.1.1 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2.1 p.2.1.2.2 p.2.2.1 p.2.2.2.1 p.2.2.2.2|
  have hs : IsCompact s := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hc : ContinuousOn f s := by
    intro p hp
    have ha : 0 < p.1.1 := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hp.1.1.1
    have hg : p.1.2.1 < 0 := lt_of_le_of_lt hp.1.2.2.1 (by norm_num : (-1:ℝ)/2 < 0)
    have hu : 0 < p.2.1.1 := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hp.2.1.1.1
    have hv : p.2.1.2.1 < 0 := lt_of_le_of_lt hp.2.1.2.2.1 (by norm_num : (-1:ℝ)/2 < 0)
    apply ContinuousAt.continuousWithinAt
    simp only [f,rem]
    fun_prop (disch := simp [ha.ne',hu.ne',hg.ne,hv.ne])
  obtain ⟨K,hK⟩ := (hs.image_of_continuousOn hc).bddAbove
  refine ⟨max 0 K,le_max_left _ _,?_⟩
  intro a g b u v w x y z ha hu hx hy hz
  obtain ⟨x₀,x₁⟩ := abs_le.mp hx
  obtain ⟨y₀,y₁⟩ := abs_le.mp hy
  obtain ⟨z₀,z₁⟩ := abs_le.mp hz
  exact le_trans (hK (show f ((a,g,b),(u,v,w),x,y,z) ∈ f '' s from
    ⟨((a,g,b),(u,v,w),x,y,z),⟨ha,hu,⟨x₀,y₀,z₀⟩,x₁,y₁,z₁⟩,rfl⟩)) (le_max_right ..)

end
end MAIS.O4.Endpoint
