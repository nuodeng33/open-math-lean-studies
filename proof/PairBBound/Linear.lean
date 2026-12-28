module

public import PairBBound.Mixed

/-! PAIR-CHARTS. Linear back-substitution when the second column gives the bounded multiplier. -/
@[expose] public section
namespace MultiplicationBudget.PairBBound
open Filter Topology Set Polynomial
noncomputable section

namespace Mixed
variable (P : Mixed)
variable {R X Z x y z t ℓ δ : ℝ}


def denominator (t ℓ : ℝ) := 1-ℓ*P.w*t

def det (t ℓ B : ℝ) :=
  P.denominator t ℓ*(1-ℓ*P.l) - (ℓ*P.j)*(ℓ*B*t)

def dx (X x t ℓ : ℝ) := -(x-ℓ*P.first X)/P.denominator t ℓ

def rhs (X Z z t ℓ u : ℝ) :=
  -(z-ℓ*P.third X Z z)+ℓ*(P.k+2*P.w*Z)*t*u

def dy (X Z y z t ℓ u B : ℝ) :=
  ((1-ℓ*P.l)*(-(y-ℓ*P.second X Z z)) + (ℓ*P.j)*P.rhs X Z z t ℓ u) / P.det t ℓ B

def dz (X Z y z t ℓ u B : ℝ) :=
  (P.denominator t ℓ*P.rhs X Z z t ℓ u +
    (ℓ*B*t)*(-(y-ℓ*P.second X Z z))) / P.det t ℓ B

lemma dx_correct (he : P.denominator t ℓ ≠ 0) (X x : ℝ) :
    x + P.dx X x t ℓ = ℓ*P.first (X+t*P.dx X x t ℓ) := by
  have hu : P.denominator t ℓ*P.dx X x t ℓ = -(x-ℓ*P.first X) := mul_div_cancel₀ _ he
  unfold denominator first at hu
  unfold first
  linear_combination hu

lemma yz_correct {B : ℝ} (hh : P.h = 0) (he : P.det t ℓ B ≠ 0)
    (X Z y z u : ℝ) (hb : B = P.m+2*P.w*(X+t*u)) :
    let v := P.dy X Z y z t ℓ u B
    let r := P.dz X Z y z t ℓ u B
    y+v = ℓ*P.second (X+t*u) (Z+t*v) (z+r) ∧
    z+r = ℓ*P.third (X+t*u) (Z+t*v) (z+r) := by
  let v := P.dy X Z y z t ℓ u B
  let r := P.dz X Z y z t ℓ u B
  have hv : P.denominator t ℓ*v-ℓ*P.j*r = -(y-ℓ*P.second X Z z) := by
    unfold v r dy dz
    field_simp
    unfold det;ring
  have hr : (1-ℓ*P.l)*r-ℓ*B*t*v = P.rhs X Z z t ℓ u := by
    unfold v r dy dz
    field_simp
    unfold det;ring
  change y+v = _ ∧ z+r = _
  constructor
  · unfold denominator second at hv
    rw [hh] at hv
    unfold second;rw [hh]
    linear_combination hv
  unfold rhs third at hr
  rw [hb] at hr
  unfold third
  linear_combination hr

end Mixed

end
end MultiplicationBudget.PairBBound
