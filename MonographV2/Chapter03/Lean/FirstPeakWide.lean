import FirstPeakSlopeThird
import FirstPeakTransport

/-! The two homogeneous lower layers after rescaling the independent shifts. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Wide
variable {R : Type} [CommRing R]

def B (s r : R) := C s*X^2+C r*X

def E (W : R[X]) (t s r : R) := C t*W+B s r

def J (V P : R[X]) (t s r : R) :=
  let p := P.coeff 11
  C (-(t*p))*X^3+C (-(s*p))*X+C (-t*(P.coeff 8-V.coeff 5*p)-r*p)

def Q (W : R[X]) (t s r : R) := C (t^2)*W+C (2*t)*B s r

def quad (T V W L P : R[X]) (t s r : R) :=
  B s r*B s r*V-C (s^2)*T-Q W t s r*L-E W t s r*J V P t s r

def lin (T V W P : R[X]) (t s r : R) := E W t s r*P+T*J V P t s r

def cube (W : R[X]) (t s r : R) :=
  C (t^3)*(W*W)+C (3*t^2)*(W*B s r)+C (2*t)*(B s r*B s r)+C (s^2)*(E W t s r)

def lower (T V W L P O : R[X]) (z t s r : R) :=
  quad T V W L P t s r-C z*lin T V W P t s r+C (z^2)*O

def slope (V L P : R[X]) (z t s r : R) :=
  2*B s r*V-C z*P-C (2*t)*L+C (t*P.coeff 11)*X^3

variable {K : Type} [Field K]

theorem decomposition (T V W L P O : K[X]) (t s r : K) :
    main T V W L P O t 0 s r=lower T V W L P O 1 t s r-cube W t s r := by
  simp only [main,small,dFactor,lower,quad,lin,cube,Q,J,E,B,map_mul,map_sub,
    map_neg,map_pow,map_zero,map_one,map_ofNat]
  ring

theorem dilation (T V W L P O : K[X]) (z t s r : K) :
    C (z^3)*main T V W L P O t 0 s r=
    C z*lower T V W L P O z (z*t) (z*s) (z*r)-cube W (z*t) (z*s) (z*r) := by
  rw [decomposition]
  simp only [lower,quad,lin,cube,Q,J,E,B,map_mul,map_pow,map_neg,map_sub,map_one,map_ofNat]
  ring

theorem lift_slope (V L P : K[X]) (z t s r : K) :
    slope V L P z (z*t) (z*s) (z*r)=C z*(delta V L P t s r+C (t*P.coeff 11)*X^3) := by
  simp only [slope,delta,B,small,map_mul,map_zero,map_ofNat]
  ring

theorem scale_cut {T V W : K[X]} (L P O : K[X]) (z t c s r : K)
    (i : ℕ) (hi : i=3 ∨ 4 < i) (hv : Centered V 8) (hw : Centered W 4) :
    z^3*cut V i (main T V W L P O t c s r)=
      z*cut V i (lower T V W L P O z (z*t) (z*s) (z*r))-
        cut V i (cube W (z*t) (z*s) (z*r))+
      z^2*c*cut V i (slope V L P z (z*t) (z*s) (z*r)) := by
  have e : cut V i (main T V W L P O t c s r)=cut V i (main T V W L P O t 0 s r)+
      c*cut V i (delta V L P t s r+C (t*P.coeff 11)*X^3) := by
    have cx : cut V i (X^3)=if i=3 then 1 else 0 := by
      rw [cut,coeff_X_pow,coeff_X_pow,ite_eq_right (by decide : 8≠3),zero_mul,sub_zero]
    rw [cut_add,cut_scale,cx]
    rcases hi with rfl|h
    · rw [ite_eq_left rfl,mul_one]
      exact main_cut_three L P O t c s r hv hw
    rw [ite_eq_right (by omega),mul_zero,add_zero]
    exact main_cut L P O t c s r i h hv hw
  rw [e,mul_add,←cut_scale,dilation,cut_sub,cut_scale,lift_slope,cut_scale]
  ring

#print axioms decomposition
#print axioms dilation
#print axioms lift_slope
#print axioms scale_cut
end Wide
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
