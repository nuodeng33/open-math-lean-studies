import SecondOriginalHighQuadratic
import BRowScheme
import FirstPoleRescale

/-! The third coefficient is governed by a monic quadratic. The fourth
coefficient, the two further shifts and the two reading errors remain free. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Cubic
open Polynomial OrderedB BRowBridge
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 21000

section
variable {R : Type} [CommRing R] [Nontrivial R] [Algebra ℚ R]

def baseSection (Y : R[X]) (w : RowInput R) := sectionT Y {w with x:=0}

def slope (Y : R[X]) (w : RowInput R) :=
  let Z := baseSection Y w
  (lOf Y Z).coeff 3-(wOf Y Z).coeff 2*w.g-(wOf Y Z).coeff 1*w.f

def changeTerm (Y : R[X]) (w : RowInput R) := w.x*hOf Y (baseSection Y w)

theorem monic {Y : R[X]} (hy : Centered Y 32) (w : RowInput R)
    (h7 : (secS Y w).coeff 7 = 0) :
    (changeTerm Y w)^2 =
      2*hOf Y (baseSection Y w)*(pOf Y (baseSection Y w)).coeff 7 +
      2*changeTerm Y w*slope Y w := by
  let Z := baseSection Y w
  have e := (actual_second_high_quadratic hy w).1
  have h := (actual_second_H_constant hy {w with x:=0}).2.2.2.2
  dsimp only at e h
  rw [h7,←h] at e
  change 6*0=6*(pOf Y Z).coeff 7+6*w.x*slope Y w-3*hOf Y Z*w.x^2 at e
  change (w.x*hOf Y Z)^2=2*hOf Y Z*(pOf Y Z).coeff 7+2*(w.x*hOf Y Z)*slope Y w
  apply sub_eq_zero.mp
  apply three_mul_eq_zero
  linear_combination hOf Y Z*e

theorem physical_monic (z : AffineB.Labels R) :
    let Y := AffineB.F z
    let w := origInput z
    (changeTerm Y w)^2 =
      2*hOf Y (baseSection Y w)*(pOf Y (baseSection Y w)).coeff 7 +
      2*changeTerm Y w*slope Y w :=
  monic (AffineB.F_top z) _ (congrFun (original_rows z) 0)

theorem read_cubic (z : AffineB.Labels R) :
    let Y := AffineB.F z
    let w := origInput z
    (AffineB.twelfth z).coeff 3 =
      (baseSection Y w).coeff 3 - half (changeTerm Y w) := by
  let Y := AffineB.F z
  let w := origInput z
  have D : (sectionT Y w).coeff 3 = (AffineB.twelfth z).coeff 3 := by
    have he : sectionT Y w = originalT z := (originalT_agree z).1
    rw [he,originalT]
    dsimp only
    rw [coeff_sub,coeff_sub,coeff_C_mul,(origW_center z).prev (by decide),
      coeff_eq_zero_above (small_bound _ _ _) (by decide : 2<3)]
    ring
  change (AffineB.twelfth z).coeff 3 = _
  rw [←D,actual_original_x_section (AffineB.F_top z) w,coeff_sub,coeff_C_mul,
    coeff_X_pow,ite_eq_left rfl,mul_one]
  rfl

end

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

theorem monic_bound {u H P D : K} (h : u^2=2*H*P+2*u*D)
    (two : v 2≤1) (hh : v H≤1) (hp : v P≤1) (hd : v D≤1) : v u≤1 := by
  by_contra! hu
  have f : v (2*H*P) ≤ v u :=
    (Six.times_bounded v (Six.times_bounded v two hh) hp).trans hu.le
  have g : v (2*u*D) ≤ v u := by
    rw [map_mul,map_mul]
    exact (mul_le_of_le_one_right zero_le hd).trans (mul_le_of_le_one_left zero_le two)
  have m := v.map_add_le f g
  rw [←h,map_pow,pow_two] at m
  have hlt := mul_lt_mul_of_pos_left hu (zero_lt_one.trans hu)
  rw [mul_one] at hlt
  exact (not_lt_of_ge m) hlt

#print axioms monic
#print axioms physical_monic
#print axioms read_cubic
#print axioms monic_bound
end
end MultiplicationBudget.BReflection.GeometricMass.Cubic
