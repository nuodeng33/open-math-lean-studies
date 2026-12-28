module

public import PairBBound.Shear

/-! PAIR-CHARTS. After solving the first two pole equations, the third is quadratic in the multiplier and affine in the visible third coordinate. -/
@[expose] public section
namespace MultiplicationBudget.PairBBound
open Filter Topology Set Polynomial
noncomputable section

structure Mixed where
  w : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  h : ℝ
  j : ℝ
  k : ℝ
  l : ℝ
  m : ℝ

namespace Mixed
variable (P : Mixed)
variable {R X Z x y z t ℓ δ : ℝ}

def first (X : ℝ) := P.a + P.w*X
def second (X Z z : ℝ) := P.b + P.h*X + P.j*z + P.w*Z
def third (X Z z : ℝ) := P.c + P.k*X + P.l*z + (P.m + 2*P.w*X)*Z

def u (R x : ℝ) := x/(R*P.w)
def v (R x y : ℝ) := (y/R-P.h*P.u R x)/P.w
def q := -P.j/P.w

def linearS (R X Z x y z : ℝ) :=
  R*((P.k+2*P.w*Z)*P.u R x + (P.m+2*P.w*X)*P.v R x y) - z

def linearT (R X ℓ : ℝ) := R*(P.l+(P.m+2*P.w*X)*P.q-ℓ)

def quadratic (R x y : ℝ) := 2*R*P.w*P.u R x*P.v R x y

def mixed (R x : ℝ) := 2*R*P.w*P.u R x*P.q-1

lemma first_shift (hr : R ≠ 0) (hw : P.w ≠ 0) (h : P.first X = ℓ*x) (s : ℝ) :
    P.first (X+s*P.u R x) = (ℓ+s/R)*x := by
  rw [first] at h ⊢
  rw [mul_add,←add_assoc,h,u]
  field_simp

lemma second_shift (hw : P.w ≠ 0) (h : P.second X Z z = ℓ*y) (s t : ℝ) (R x : ℝ) :
    P.second (X+s*P.u R x) (Z+s*P.v R x y+t*P.q) (z+t) = (ℓ+s/R)*y := by
  have hv : P.w*P.v R x y = y/R-P.h*P.u R x := mul_div_cancel₀ _ hw
  have hq : P.w*P.q = -P.j := mul_div_cancel₀ _ hw
  unfold second at h ⊢
  linear_combination h + s*hv + t*hq

lemma third_shift (hr : R ≠ 0) (X Z x y z ℓ s t : ℝ) :
    R*(P.third (X+s*P.u R x) (Z+s*P.v R x y+t*P.q) (z+t) - (ℓ+s/R)*(z+t)) =
    R*(P.third X Z z - ℓ*z) + P.linearS R X Z x y z*s + P.quadratic R x y*s^2 +
      P.linearT R X ℓ*t + P.mixed R x*s*t := by
  have he : R*(s/R) = s := mul_div_cancel₀ _ hr
  unfold linearS linearT quadratic mixed third
  linear_combination -(z+t)*he

lemma mixed_eq (hr : R ≠ 0) (hw : P.w ≠ 0) (x : ℝ) :
    P.mixed R x = 2*x*P.q-1 := by
  unfold mixed u
  field_simp

theorem exact_shift (hr : R ≠ 0) (hw : P.w ≠ 0) (hx : P.first X = ℓ*x)
    (hy : P.second X Z z = ℓ*y) (hd : 0 < δ) (hz : |R*(P.third X Z z - ℓ*z)| ≤ δ^2)
    (hm : |2*x*P.q| ≤ 1/2) :
    ∃ s t : ℝ, |s| ≤ δ ∧ |t| ≤ (4+2*|P.quadratic R x y|)*δ ∧
      P.first (X+s*P.u R x) = (ℓ+s/R)*x ∧
      P.second (X+s*P.u R x) (Z+s*P.v R x y+t*P.q) (z+t) = (ℓ+s/R)*y ∧
      P.third (X+s*P.u R x) (Z+s*P.v R x y+t*P.q) (z+t) = (ℓ+s/R)*(z+t) := by
  have he : 1/2 ≤ |P.mixed R x| := by
    rw [P.mixed_eq hr hw]
    linarith [le_abs_self (2*x*P.q),neg_le_abs (2*x*P.q-1)]
  obtain ⟨s,t,hs,ht,h⟩ := shear_zero hd hz he (P.quadratic R x y)
    (P.linearS R X Z x y z) (P.linearT R X ℓ)
  refine ⟨s,t,hs,ht,P.first_shift hr hw hx s,P.second_shift hw hy s t R x,?_⟩
  rw [←P.third_shift hr] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hr)

end Mixed

end
end MultiplicationBudget.PairBBound
