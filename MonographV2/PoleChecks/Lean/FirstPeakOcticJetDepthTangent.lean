import FirstPeakOcticJetDepthTwo
import FirstPeakOcticPairCancel

/-! Before specialization, isolate the derivative of the projected constant column. The cubic shift enters through the coefficient of the eleventh slot. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace Depth
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates
open Residual.Paired QuarticPole
open InverseX (h0 h1 η)

variable {K : Type} [Field K] [CharZero K] {y : K[X]} {w : RowInput K} {a b : K}

def probe (w : RowInput K) (s r : K) :=
  {w with x:=0,u:=0,t:=0,c:=0,s:=s,r:=r}

theorem at_origin (hy : Centered y 32) (w : RowInput K) (i : ℕ) (hi : 2 ≤ i) :
    firstCoefficient y (probe w 0 0) i+(secS y (probe w 0 0)).coeff i=0 := by
  let h := probe w 0 0
  have s := slots (w:=h) hy rfl rfl
  have e := paired_identity (w:=h) hy rfl (by change (0:K)=2*0;rw [mul_zero]) rfl rfl
  have c : secC y h=secV y h := by simp [secC,cFactor,lowCorr,h,probe]
  have d : secD y h=sectionT y h := by simp [secD,dFactor,h,probe]
  dsimp only at e
  rw [c,d] at e
  change firstCoefficient y h i+(secS y h).coeff i=0
  rw [s.first_eq _ hi,←e,coeff_sub,coeff_C_mul]
  rw [show h.s=0 from rfl,show h.r=0 from rfl]
  ring

theorem displacement (hy : Centered y 32) (w : RowInput K) (i : ℕ) (hi : 3 ≤ i) :
    (pOf y (sectionT y w)).coeff i=
      (pOf y (section0 y w)).coeff i+entry y w*(secV y w).coeff (i-3) := by
  let Z := section0 y w
  let p := entry y w
  obtain ⟨h,v,_⟩ := zero_section_shifts hy w
  have e : p=w.x*hOf y Z := (sectionT_ok hy w).P11.trans (congrArg (w.x*·) h)
  have t : sectionT y w=Z+C (-half p)*X^3 := by
    rw [actual_original_x_section hy,e,map_neg,neg_mul,sub_eq_add_neg];rfl
  have hz : Centered Z 12 := section_center _ _
  have m := cubic_change hy hz (-half p) (i-3)
  rw [Nat.sub_add_cancel hi,mul_neg,two_half,neg_mul,sub_neg_eq_add] at m
  rw [secV,v,t]
  exact m

def offset (V : K[X]) (i : ℕ) := (V.coeff (i-3)-V.coeff 5*V.coeff i)/3

theorem decompose (hy : Centered y 32) (ha : a=Force.evenHead y w)
    (hb : b=Force.oddHead y w) (na : a≠0) (nb : b≠0) (i : ℕ) (hi : 3 ≤ i) :
    let p := fun s r => firstCoefficient y (probe w s r) i
    firstCoefficient y w i=p 0 0+(w.s/a)*(p a 0-p 0 0)+(w.r/b)*(p 0 b-p 0 0)-
      η y w*offset (secV y w) i := by
  have g := slots hy ha hb
  let V := secV y w
  let P := pOf y (section0 y w)
  have hv : V=vOf y (section0 y w) := (zero_section_shifts hy w).2.1
  have f (s r : K) : firstCoefficient y (probe w s r) i=
      2*(s*V.coeff (i-2)+r*V.coeff (i-1))-P.coeff i-
      (2*s*V.coeff 6-P.coeff 8)*V.coeff i := by
    have m : Slots y (probe w s r) a b := slots (w:=probe w s r) hy ha hb
    rw [m.first_eq _ (by omega),hv]
    rfl
  dsimp only
  rw [g.first_eq i (by omega),displacement hy w i hi,displacement hy w 8 (by decide),
    g.p11,f,f,f]
  dsimp only [offset,P,V]
  norm_num
  field_simp
  ring

#print axioms at_origin
#print axioms displacement
#print axioms decompose
end Depth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! The constant-column slope is a fixed triangular combination of three projected mixed coefficients. Correcting by the matching high rows makes the zeroth term vanish. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace Depth
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates
open Residual.Paired QuarticPole
open InverseX (h0 h1 η)

variable {K : Type} [Field K] [CharZero K] {y : K[X]} {w : RowInput K} {a b : K}

def correction (y : K[X]) (p : ℕ → K) := p 3-(y.coeff 29*p 6+y.coeff 30*p 5)/8

omit [CharZero K] in
theorem split_slope (V L P : K[X]) (s r : K) (i : ℕ) :
    project V i (Wide.slope V L P 1 1 s r)=
      project V i (Wide.slope V L P 1 0 s r)+project V i (Wide.slope V L P 0 1 0 0) := by
  have k : Wide.slope V L P 1 1 s r=
      Wide.slope V L P 1 0 s r+Wide.slope V L P 0 1 0 0 := by
    simp only [Wide.slope,Wide.B,map_one,map_zero,mul_zero,zero_mul]
    ring
  rw [k,project,coeff_add,coeff_add,project,project]
  ring

theorem lift_eq (y : K[X]) (w : RowInput K) (a b : K) :
    let h := firstCoefficient y w
    lift y w a b=![0,0,0,0,h 6/a,h 5/b,correction y h/(a*b)] := by
  funext i
  fin_cases i <;>
    norm_num [lift,face,main,Paired.factor,bottom,actual,term,adjusted,
      QuarticPole.family,QuarticPole.quad,QuarticPole.third,correction,firstCoefficient,split_slope] <;> ring

theorem lift_cancel (hy : Centered y 32) (w : RowInput K) (a b : K) :
    lift y (probe w 0 0) a b 4= -(sixth y w a).c0 ∧
    lift y (probe w 0 0) a b 6= -(thirdLine y w a b).c0 := by
  let h := probe w 0 0
  obtain ⟨s,t⟩ := Depth.sampled hy h a b 0
  change (secS y h).coeff 6/a=(sixth y w a).eval 0 at s
  change ((secS y h).coeff 3-algebraMap ℚ K (1/8)*
    (y.coeff 29*(secS y h).coeff 6+y.coeff 30*(secS y h).coeff 5))/(a*b)=
    (thirdLine y w a b).eval 0 at t
  simp only [Cubic.eval,zero_mul,add_zero] at s t
  have f (i : ℕ) (hi : 2 ≤ i) :
      firstCoefficient y h i= -(secS y h).coeff i := eq_neg_of_add_eq_zero_left (at_origin hy w i hi)
  change lift y h a b 4= _ ∧ lift y h a b 6= _
  rw [lift_eq,←s,←t]
  norm_num [correction,f 6 (by decide),f 3 (by decide),f 5 (by decide)]
  all_goals ring

#print axioms split_slope
#print axioms lift_eq
#print axioms lift_cancel
end Depth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! The two paired differences in normalized coordinates. The factors of the residual derivative are b in the sixth slot and one in the corrected third slot. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace Depth
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates
open Residual.Paired QuarticPole
open InverseX (h0 h1 η)

variable {K : Type} [Field K] [CharZero K] {y : K[X]} {w : RowInput K} {a b : K}

def edge (y : K[X]) (w : RowInput K) (a b : K) (i : Fin 7) (s r : K) :=
  lift y (probe w s r) a b i-lift y (probe w 0 0) a b i

def bridge (y : K[X]) (w : RowInput K) (a b : K) (i : Fin 7) (d : K) :=
  w.s/a*edge y w a b i a 0+w.r/b*edge y w a b i 0 b-η y w/(a*b)*d

theorem tangent (hy : Centered y 32) (ha : a=Force.evenHead y w)
    (hb : b=Force.oddHead y w) (na : a≠0) (nb : b≠0) :
    let h := offset (secV y w)
    lift y w a b 4+(sixth y w a).c0=bridge y w a b 4 (b*h 6) ∧
    lift y w a b 6+(thirdLine y w a b).c0=bridge y w a b 6 (correction y h) := by
  obtain ⟨e,f⟩ := lift_cancel hy w a b
  have m := decompose hy ha hb na nb
  let p := firstCoefficient y w
  let q := fun s r => firstCoefficient y (probe w s r)
  let h := offset (secV y w)
  have g : correction y p=correction y (q 0 0)+
      w.s/a*(correction y (q a 0)-correction y (q 0 0))+
      w.r/b*(correction y (q 0 b)-correction y (q 0 0))-η y w*correction y h := by
    unfold correction p
    rw [m 6 (by decide),m 5 (by decide),m 3 (by decide)]
    dsimp only [q,h]
    ring
  dsimp only
  have ex := congrArg Neg.neg e
  have fx := congrArg Neg.neg f
  rw [neg_neg] at ex fx
  rw [←ex,←fx]
  unfold bridge edge
  simp only [lift_eq]
  constructor
  · change p 6/a+ -(q 0 0 6/a)=w.s/a*(q a 0 6/a-q 0 0 6/a)+
      w.r/b*(q 0 b 6/a-q 0 0 6/a)-η y w/(a*b)*(b*h 6)
    unfold p
    rw [m 6 (by decide)]
    dsimp only [q,h]
    field_simp
    ring
  change correction y p/(a*b)+ -(correction y (q 0 0)/(a*b))=
    w.s/a*(correction y (q a 0)/(a*b)-correction y (q 0 0)/(a*b))+
    w.r/b*(correction y (q 0 b)/(a*b)-correction y (q 0 0)/(a*b))-
      η y w/(a*b)*correction y h
  rw [g]
  ring

#print axioms tangent
end Depth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
