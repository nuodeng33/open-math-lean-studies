import FirstPoleFreeDef
import FirstPoleWideThin

/-! Exact low projections for the odd direction selected by the fifth slot of L. The last column retains the entire third projection in the physical coordinates. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 5500000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

namespace Horizontal

open Linear
def skew (V W R : K[X]) := cut V 3 R-W.coeff 2*cut V 5 R-W.coeff 1*cut V 6 R
def a6 (V : K[X]) := V.coeff 4-V.coeff 6^2
def a5 (V : K[X]) := V.coeff 3-V.coeff 6*V.coeff 5
def a3 (V W : K[X]) :=
  V.coeff 1-V.coeff 6*V.coeff 3-W.coeff 2*a5 V-W.coeff 1*a6 V
def b3 (V W : K[X]) := V.coeff 2-W.coeff 2*V.coeff 4-W.coeff 1*V.coeff 5

theorem skew_eq (V W R : K[X]) :
    skew V W R=mixedRow W R-R.coeff 8*mixedRow W V := by
  unfold skew mixedRow cut
  ring

section
variable {V L : K[X]}
theorem column_values (W P : K[X]) (z x y : K)
    (v : Centered V 8) (l : L.natDegree≤6) :
    let S := Peak.Wide.slope V L P z 1 x y
    cut V 6 S=2*x*a6 V+2*y*V.coeff 5-z*cut V 6 P-2*L.coeff 6 ∧
    cut V 5 S=2*x*a5 V+2*y*V.coeff 4-z*cut V 5 P-2*L.coeff 5 ∧
    skew V W S=2*x*a3 V W+2*y*b3 V W-z*skew V W P-2*adjustedJ W L+P.coeff 11 := by
  intro S
  have f : S=C (2*x)*(X^2*V)+C (2*y)*(X*V)-
      C z*P-C 2*L+C (P.coeff 11)*X^3 := by
    unfold S
    simp only [Peak.Wide.slope,Peak.Wide.B,map_mul,map_ofNat,map_one]
    ring
  have at₈ : S.coeff 8=2*x*V.coeff 6-z*P.coeff 8 := by
    rw [f]
    simp only [coeff_add,coeff_sub,coeff_C_mul]
    norm_num [coeff_X_pow_mul',coeff_X_mul,coeff_X_pow,
      show V.coeff 7=0 from v.prev (by decide),coeff_eq_zero_above l (by decide : 6<8)]
  have at₆ : S.coeff 6=2*x*V.coeff 4+2*y*V.coeff 5-z*P.coeff 6-2*L.coeff 6 := by
    rw [f]
    simp only [coeff_add,coeff_sub,coeff_C_mul]
    norm_num [coeff_X_pow_mul',coeff_X_mul,coeff_X_pow]
  have at₅ : S.coeff 5=2*x*V.coeff 3+2*y*V.coeff 4-z*P.coeff 5-2*L.coeff 5 := by
    rw [f]
    simp only [coeff_add,coeff_sub,coeff_C_mul]
    norm_num [coeff_X_pow_mul',coeff_X_mul,coeff_X_pow]
  have at₃ : S.coeff 3=2*x*V.coeff 1+2*y*V.coeff 2-z*P.coeff 3-2*L.coeff 3+P.coeff 11 := by
    rw [f]
    simp only [coeff_add,coeff_sub,coeff_C_mul]
    norm_num [coeff_X_pow_mul',coeff_X_mul,coeff_X_pow]
  unfold skew cut a3 b3 a5 a6 adjustedJ
  rw [at₈,at₆,at₅,at₃]
  exact ⟨by ring,by ring,by ring⟩

#print axioms column_values
end

section
variable {A : ValuationSubring K} {ω z : K}
variable {T V W L P O : K[X]} {t c s r : K}
variable (h : Window A ω T V W L P O t c s r z)
include h

theorem low_values :
    let x := z*s
    let y := z*r
    let q := z^2*c
    let R := Peak.Wide.lower T V W L P O z 1 x y
    kCol V W=3*x+2*q*L.coeff 6-z*cut V 6 R-
      q*(2*x*a6 V+2*y*V.coeff 5-z*cut V 6 P) ∧
    lambdaCol V W=3*y+2*q*L.coeff 5-z*cut V 5 R-
      q*(2*x*a5 V+2*y*V.coeff 4-z*cut V 5 P) ∧
    adjustedH V W=4*x*y+q*(2*adjustedJ W L-P.coeff 11)-z*skew V W R-
      q*(2*x*a3 V W+2*y*b3 V W-z*skew V W P) := by
  intro x y q R
  let S := Peak.Wide.slope V L P z 1 x y
  obtain ⟨_,c6,c5,c3⟩ := Peak.Wide.cube_slots h.oct h.quart 1 x y
  have e6 := h.normalized 6 (by decide)
  have e5 := h.normalized 5 (by decide)
  have e3 := h.normalized 3 (by decide)
  change cut V 6 (Peak.Wide.cube W 1 x y)=z*cut V 6 R+q*cut V 6 S at e6
  change cut V 5 (Peak.Wide.cube W 1 x y)=z*cut V 5 R+q*cut V 5 S at e5
  change cut V 3 (Peak.Wide.cube W 1 x y)=z*cut V 3 R+q*cut V 3 S at e3
  rw [c6] at e6
  rw [c5] at e5
  rw [c3] at e3
  obtain ⟨s6,s5,s3⟩ := column_values W P z x y h.oct h.deg
  change cut V 6 S=_ at s6
  change cut V 5 S=_ at s5
  change skew V W S=_ at s3
  refine ⟨?_,?_,?_⟩
  · unfold kCol
    linear_combination -e6-q*s6
  · unfold lambdaCol
    linear_combination -e5-q*s5
  unfold adjustedH skew
  unfold skew at s3
  linear_combination -e3+W.coeff 2*e5+W.coeff 1*e6-q*s3

#print axioms low_values
end


def lowSix (V P R : K[X]) (q ω b u : K) :=
  -cut V 6 R-b*(u*a6 V+ω*V.coeff 5)+q*cut V 6 P
def lowFive (V P R : K[X]) (q ω b u : K) :=
  -(cut V 5 R/ω)-b*(u*(a5 V/ω)+V.coeff 4)+q*(cut V 5 P/ω)
def lowThree (V W P R : K[X]) (q ω b u : K) :=
  skew V W R/ω+b*(u*(a3 V W/ω)+b3 V W)-q*(skew V W P/ω)

section
variable {A : ValuationSubring K} {ω z : K}
variable {T V W L P O : K[X]} {t c s r : K}
variable (h : Window A ω T V W L P O t c s r z)
include h

theorem scale_columns {u b : K} (g : L.coeff 5=ω)
    (x0 : z*s=z*r/ω*u) (b0 : z*b=2*(z^2*c)*(z*r/ω)) :
    let x := z*s
    let d := z*r/ω
    let q := z^2*c
    let R := Peak.Wide.lower T V W L P O z 1 x (z*r)
    kCol V W=3*x+2*q*L.coeff 6+z*lowSix V P R q ω b u ∧
    lambdaCol V W/ω=3*d+2*q+z*lowFive V P R q ω b u ∧
    adjustedH V W/ω=4*x*d+q*(2*(adjustedJ W L/ω)-P.coeff 11/ω)-z*lowThree V W P R q ω b u := by
  intro x d q R
  obtain ⟨e6,e5,e3⟩ := low_values h
  change kCol V W=3*x+2*q*L.coeff 6-z*cut V 6 R-
    q*(2*x*a6 V+2*(z*r)*V.coeff 5-z*cut V 6 P) at e6
  change lambdaCol V W=3*(z*r)+2*q*L.coeff 5-z*cut V 5 R-
    q*(2*x*a5 V+2*(z*r)*V.coeff 4-z*cut V 5 P) at e5
  change adjustedH V W=4*x*(z*r)+q*(2*adjustedJ W L-P.coeff 11)-z*skew V W R-
    q*(2*x*a3 V W+2*(z*r)*b3 V W-z*skew V W P) at e3
  change x=d*u at x0
  change z*b=2*q*d at b0
  have id : d*ω=z*r := div_mul_cancel₀ _ h.ne
  refine ⟨?_,?_,?_⟩
  · unfold lowSix
    linear_combination e6+(u*a6 V+ω*V.coeff 5)*b0-2*q*a6 V*x0+2*q*V.coeff 5*id
  · unfold lowFive
    rw [g] at e5
    unfold d at b0 x0 ⊢
    linear_combination e5/ω+(u*(a5 V/ω)+V.coeff 4)*b0-2*q*(a5 V/ω)*x0+2*q*div_self h.ne
  unfold lowThree
  unfold d at b0 x0 ⊢
  linear_combination e3/ω+(u*(a3 V W/ω)+b3 V W)*b0-2*q*(a3 V W/ω)*x0

#print axioms scale_columns
end

end Horizontal
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
