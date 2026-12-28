import FirstPeakOcticJetDepthValues
import FirstPeakTenthQuarticHigh

/-! The true coefficients at the original section, including the shift by the freely chosen half-difference. All three mixed quantities are exact. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace Depth
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates
open Residual.Paired QuarticPole
open InverseX (h0 h1 η)

open Tenth.Rescaled
variable {K : Type} [Field K] [CharZero K] {y : K[X]} {w : RowInput K}
    {a b : K}

def seed (y : K[X]) (w : RowInput K) := Source.input y (sectionT y w) (stub w 0 0 0 0) (entry y w)
def mix (w : RowInput K) (a b : K) := a*w.g+b*w.f
def core (y : K[X]) (w : RowInput K) (a b : K) := h1 y w+3*mix w a b
def shift7 (y : K[X]) (w : RowInput K) :=
  ((y.coeff 30)*(secV y w).coeff 6/4-(secV y w).coeff 4)/3

structure Slots (y : K[X]) (w : RowInput K) (a b : K) : Prop where
  ok : SectionOK y w (sectionT y w)
  oct : Centered (secV y w) 8
  fourth : Centered (secW y w) 4
  low : (lOf y (sectionT y w)).natDegree≤6
  u6 : (secV y w).coeff 6= -2*a+y.coeff 30/4
  u5 : (secV y w).coeff 5= -2*b+y.coeff 29/4
  t2 : (secW y w).coeff 2=3*a+y.coeff 30/8
  t1 : (secW y w).coeff 1=3*b+y.coeff 29/8
  p11 : entry y w=η y w/3
  p7 : (pOf y (sectionT y w)).coeff 7=h0 y w+entry y w*(secV y w).coeff 4
  l3 : (lOf y (sectionT y w)).coeff 3-entry y w-
    (y.coeff 29*w.f+y.coeff 30*w.g)/8=core y w a b-η y w/2

theorem slots (hy : Centered y 32) (ha : a=Force.evenHead y w)
    (hb : b=Force.oddHead y w) : Slots y w a b := by
  subst a b
  have ok := sectionT_ok hy w
  obtain ⟨v6,v5,j2,j1,h⟩ := actual_second_H_constant hy w
  have c : 3*hOf y (sectionT y w)=Force.valueH y w := by
    rw [section_h hy];exact InverseX.read_prefix hy w
  have eq := zero_section_shifts hy w
  obtain ⟨_,d⟩ := actual_second_high_quadratic hy w
  have e : entry y w=w.x*hOf y (sectionT y w) := ok.P11
  refine ⟨ok,v_top hy ok.cent,w_top hy ok.cent,degree_drop_of_coeff
    (Nat.le_of_lt_succ (show (lOf y (sectionT y w)).natDegree<8 from l_bound hy ok.cent))
      ok.L7 (by decide),?_,?_,?_,?_,?_,?_,?_⟩
  · rw [secV,v6,Force.evenHead];ring
  · rw [secV,v5,Force.oddHead];ring
  · rw [secW,j2,Force.evenHead];ring
  · rw [secW,j1,Force.oddHead];ring
  · rw [e,η];linear_combination w.x*c/3
  · rw [e,eq.1,secV,eq.2.1]
    exact eq.2.2.2.2
  rw [←h,c] at d
  change 8*((lOf y (sectionT y w)).coeff 3-w.x*hOf y (sectionT y w))-
    y.coeff 29*w.f-y.coeff 30*w.g =
      8*h1 y w+3*((8*w.a-3*y.coeff 30)*w.g+(8*w.b-3*y.coeff 29)*w.f)-
      4*w.x*Force.valueH y w at d
  rw [e,core,mix,η]
  unfold Force.evenHead Force.oddHead
  linear_combination d/8

#print axioms slots
end Depth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! Read each coefficient of the constant column on the deep face. The ninth row keeps the full mixed correction rather than treating its coefficient as zero. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace Depth
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates
open Residual.Paired QuarticPole
open InverseX (h0 h1 η)

variable {K : Type} [Field K] [CharZero K] {y : K[X]} {w : RowInput K}
    {a b : K}

def firstCoefficient (y : K[X]) (w : RowInput K) (i : ℕ) :=
  project (secV y w) i (Wide.slope (secV y w) (lOf y (sectionT y w))
    (pOf y (sectionT y w)) 1 0 w.s w.r)

def lastCoefficient (y : K[X]) (w : RowInput K) (i : ℕ) :=
  project (secV y w) i (Wide.slope (secV y w) (lOf y (sectionT y w))
    (pOf y (sectionT y w)) 0 1 0 0)

namespace Slots
variable (g : Slots y w a b)
include g

theorem first_eq (i : ℕ) (hi : 2≤ i) :
    let V := secV y w
    let P := pOf y (sectionT y w)
    firstCoefficient y w i=
      2*(w.s*V.coeff (i-2)+w.r*V.coeff (i-1))-P.coeff i-
      (2*w.s*V.coeff 6-P.coeff 8)*V.coeff i := by
  let V := secV y w
  let L := lOf y (sectionT y w)
  let P := pOf y (sectionT y w)
  have s : Wide.slope V L P 1 0 w.s w.r=Peak.delta V L P 0 w.s w.r := by
    simp [Wide.slope,Wide.B,Peak.delta,BRowBridge.small]
  change cut V i (Wide.slope V L P 1 0 w.s w.r)=_
  rw [s,delta_cut _ _ _ _ _ hi g.oct g.low,mul_zero,zero_mul,sub_zero]

theorem last_eq (i : ℕ) :
    lastCoefficient y w i=
      -2*(lOf y (sectionT y w)).coeff i+(if i=3 then entry y w else 0) := by
  let V := secV y w
  let L := lOf y (sectionT y w)
  let P := pOf y (sectionT y w)
  have s : Wide.slope V L P 0 1 0 0= -(C 2*L)+C (entry y w)*X^3 := by
    simp [Wide.slope,Wide.B,entry,P]
  change project V i (Wide.slope V L P 0 1 0 0)=_
  rw [s,project,coeff_add,coeff_add,coeff_neg,coeff_neg,coeff_C_mul_X_pow,coeff_C_mul_X_pow,
    coeff_C_mul,coeff_C_mul,ite_eq_right (by decide : (8:ℕ)≠3)]
  have zero : L.coeff 8=0 := coeff_eq_zero_above g.low (by decide)
  rw [zero,mul_zero,neg_zero,add_zero,zero_mul,sub_zero,neg_mul]

theorem early :
    firstCoefficient y w 11= -entry y w ∧
    firstCoefficient y w 10=2*w.s ∧
    firstCoefficient y w 9=2*w.r-(secV y w).coeff 6*entry y w ∧
    firstCoefficient y w 7=2*(w.s*(secV y w).coeff 5+w.r*(secV y w).coeff 6)-
      (h0 y w+entry y w*(secV y w).coeff 4) := by
  have a : (pOf y (sectionT y w)).coeff 11=entry y w := rfl
  have h : (pOf y (sectionT y w)).coeff 9=(secV y w).coeff 6*entry y w := by
    rw [←a,g.ok.P11,show (pOf y (sectionT y w)).coeff 9=_ from g.ok.P9,mul_assoc]
    rfl
  rw [g.first_eq 11 (by decide),g.first_eq 10 (by decide),g.first_eq 9 (by decide),
    g.first_eq 7 (by decide)]
  norm_num [g.oct.top,g.oct.prev (by decide),g.ok.P10,h,g.p7,a,
    coeff_eq_zero_above g.oct.degree.le (by decide : 8<9),
    coeff_eq_zero_above g.oct.degree.le (by decide : 8<10),
    coeff_eq_zero_above g.oct.degree.le (by decide : 8<11)]

theorem late :
    lastCoefficient y w 6= -2*w.f ∧ lastCoefficient y w 5= -2*w.g ∧
    lastCoefficient y w 3= -2*(lOf y (sectionT y w)).coeff 3+entry y w := by
  rw [g.last_eq 6,g.last_eq 5,g.last_eq 3]
  norm_num [g.ok.L6,g.ok.L5]

#print axioms first_eq
#print axioms last_eq
#print axioms early
#print axioms late
end Slots
end Depth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! Normalize each constant-column coordinate separately. The mixed coefficients in the ninth and seventh rows have different companion weights. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace Depth
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates
open Residual.Paired QuarticPole
open InverseX (h0 h1 η)

variable {K : Type} [Field K] [CharZero K] {y : K[X]} {w : RowInput K}
    {a b : K}

def expression (y : K[X]) (w : RowInput K) : Fin 7 → K :=
  let u := firstCoefficient y w
  let v := lastCoefficient y w
  ![u 11,u 10,u 9,u 7-(y.coeff 29*u 10+y.coeff 30*u 9)/4,
    v 6,v 5,v 3-(y.coeff 29*v 6+y.coeff 30*v 5)/8]

theorem face_formula (y : K[X]) (w : RowInput K) (a b : K) (i : Fin 7) :
    face y w a b i=expression y w i/Paired.factor a b (bottom i) := by
  apply congrArg (· /Paired.factor a b (bottom i))
  fin_cases i <;>
    norm_num [actual,term,adjusted,bottom,QuarticPole.family,QuarticPole.quad,QuarticPole.third,expression,
      firstCoefficient,lastCoefficient] <;> ring

namespace Slots
variable (g : Slots y w a b)
include g
theorem formulas : expression y w=
    ![-η y w/3,2*w.s,2*w.r-(secV y w).coeff 6*(η y w/3),
      -h0 y w-4*(a*w.r+b*w.s)+shift7 y w*η y w,
      -2*w.f,-2*w.g,-2*core y w a b+2*η y w/3] := by
  obtain ⟨i11,i10,i9,i7⟩ := g.early
  obtain ⟨i6,i5,i3⟩ := g.late
  rw [expression]
  dsimp only
  rw [i11,i10,i9,i7,i6,i5,i3]
  funext i
  fin_cases i
  · change -entry y w= -η y w/3
    rw [g.p11];ring
  · rfl
  · change 2*w.r-(secV y w).coeff 6*entry y w=2*w.r-(secV y w).coeff 6*(η y w/3)
    rw [g.p11]
  · norm_num [shift7,g.p11,g.u6,g.u5]
    ring
  · rfl
  · rfl
  norm_num
  linear_combination -2*g.l3-g.p11

def shift6 (y : K[X]) (w : RowInput K) (a : K) := -a*(secV y w).coeff 6/3

theorem faces (ha : a≠0) (hb : b≠0) :
    let E := η y w/(a*b)
    let M := core y w a b/(a*b)
    face y w a b=
      ![-E/3,2*(w.s/a),2*(w.r/b)+shift6 y w a*E,
        -h0 y w/(a*b)-4*(w.s/a+w.r/b)+shift7 y w*E,
        -2*(w.f/a),-2*(w.g/b),-2*M+2*E/3] := by
  dsimp only
  funext i
  rw [face_formula,g.formulas]
  fin_cases i <;> norm_num [Paired.factor,bottom,shift6] <;> field_simp <;> ring

#print axioms formulas
#print axioms faces
end Slots
#print axioms face_formula
end Depth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
