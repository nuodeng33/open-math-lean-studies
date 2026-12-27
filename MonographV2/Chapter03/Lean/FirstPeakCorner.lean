import FirstPeakHeadSection

/-! The unshifted eleventh residue, after normalizing the ninth coordinate. -/

namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Head
open Polynomial OrderedB BRowBridge
open MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 44000
variable {K : Type} [Field K] [CharZero K] (w : RowInput K)

def formula_o11 :=
    num (1580/27)*u 0*u 0*u 0*u 0*u 0*u 0*u 0*u 0*u 0*u 1 +
    num (200/9)*u 0*u 0*u 0*u 0*u 0*u 0*u 1*u 1*u 1 +
    num (-7244/3)*u 0*u 0*u 0*u 1*u 1*u 1*u 1*u 1 +
    num (4)*u 1*u 1*u 1*u 1*u 1*u 1*u 1 +
    num (-1100/3)*u 0*u 0*u 0*u 0*u 0*u 0*u 0*u 1*u 2 +
    num (-19420/3)*u 0*u 0*u 0*u 0*u 1*u 1*u 1*u 2 +
    num (768)*u 0*u 1*u 1*u 1*u 1*u 1*u 2 +
    num (-1980)*u 0*u 0*u 0*u 0*u 0*u 1*u 2*u 2 +
    num (3620)*u 0*u 0*u 1*u 1*u 1*u 2*u 2 +
    num (6080/3)*u 0*u 0*u 0*u 1*u 2*u 2*u 2 +
    num (-200)*u 1*u 1*u 1*u 2*u 2*u 2 +
    num (-240)*u 0*u 1*u 2*u 2*u 2*u 2 +
    num (250/9)*u 0*u 0*u 0*u 0*u 0*u 0*u 1*u 3 +
    num (3380/9)*u 0*u 0*u 0*u 1*u 1*u 1*u 3 +
    num (-22/3)*u 1*u 1*u 1*u 1*u 1*u 3 +
    num (940/3)*u 0*u 0*u 0*u 0*u 1*u 2*u 3 +
    num (-560/3)*u 0*u 1*u 1*u 1*u 2*u 3 +
    num (-300)*u 0*u 0*u 1*u 2*u 2*u 3 +
    num (40/3)*u 1*u 2*u 2*u 2*u 3 +
    num (-100/9)*u 0*u 0*u 0*u 1*u 3*u 3 +
    num (20/9)*u 1*u 1*u 1*u 3*u 3 +
    num (40/3)*u 0*u 1*u 2*u 3*u 3 +
    num (-5/27)*u 1*u 3*u 3*u 3 +
    num (10/9)*u 0*u 0*u 0*u 0*u 0*u 0*u 0*u 4 +
    num (170/3)*u 0*u 0*u 0*u 0*u 1*u 1*u 4 +
    num (-110/3)*u 0*u 1*u 1*u 1*u 1*u 4 +
    num (-4)*u 0*u 0*u 0*u 0*u 0*u 2*u 4 +
    num (-180)*u 0*u 0*u 1*u 1*u 2*u 4 +
    num (-100/3)*u 0*u 0*u 0*u 2*u 2*u 4 +
    num (20)*u 1*u 1*u 2*u 2*u 4 +
    num (40/3)*u 0*u 2*u 2*u 2*u 4 +
    num (4/9)*u 0*u 0*u 0*u 0*u 3*u 4 +
    num (10/3)*u 0*u 1*u 1*u 3*u 4 +
    num (2)*u 0*u 0*u 2*u 3*u 4 +
    num (-2/3)*u 2*u 2*u 3*u 4 +
    num (1/9)*u 0*u 3*u 3*u 4 +
    num (-1/27)*u 4*u 4*u 4 +
    num (-8/3)*u 0*u 0*u 0*u 0*u 0*u 0*u 5 +
    num (95)*u 0*u 0*u 0*u 1*u 1*u 5 +
    num (-5)*u 1*u 1*u 1*u 1*u 5 +
    num (34)*u 0*u 0*u 0*u 0*u 2*u 5 +
    num (-15)*u 0*u 1*u 1*u 2*u 5 +
    num (9)*u 0*u 0*u 2*u 2*u 5 +
    num (-2)*u 2*u 2*u 2*u 5 +
    num (-3)*u 0*u 0*u 0*u 3*u 5 +
    num (-3)*u 0*u 2*u 3*u 5 +
    num (1/6)*u 3*u 3*u 5 +
    num (-3/4)*u 1*u 5*u 5

def O11 := Expr.lit (diff 0 Y T M 11)
theorem cert_o11 : Expr.agrees 0 O11 formula_o11=true := by decide +kernel

def corner (w : RowInput K) :=
  (((X:K[X])^32)%ₘprefixT (X^32) w 0).coeff 11

theorem actual_O : O11.read (word w 0)=corner w := by
  let y := word w 0
  have e : O11.read y=((poly y Y)%ₘ(poly y T)).coeff 11 := by
    rw [(division y (word_zero w 0) (by decide) topT okT okM div0).2]
    exact value_diff y (word_zero w 0) _ okT okM 11
  rw [←matching w 0,target] at e
  exact e

theorem ninth_corner (ha : w.a=0) (hb : w.b=1) (hd : w.d=w.f*w.g/60) :
    16200*corner w = 64800-118800*w.f+36000*w.f^2-3000*w.f^3+
      (-600+90*w.f^2-18*w.f^3+w.f^4)*w.g^3 := by
  have y0 : (u 0).read (word w 0)=w.a := var_read _ (by decide : 0<42)
  have y1 : (u 1).read (word w 0)=w.b := var_read _ (by decide : 1<42)
  have y2 : (u 2).read (word w 0)=w.d := var_read _ (by decide : 2<42)
  have y3 : (u 3).read (word w 0)=w.f := var_read _ (by decide : 3<42)
  have y4 : (u 4).read (word w 0)=w.g := var_read _ (by decide : 4<42)
  have y5 : (u 5).read (word w 0)=0 := var_read _ (by decide : 5<42)
  have a := Expr.eq_of_agrees _ (word_zero w 0) cert_o11
  simp only [formula_o11,Expr.read_mul,Expr.read_add,num_read,actual_O,
    y0,y1,y2,y3,y4,y5,ha,hb,zero_mul,mul_zero,zero_add,add_zero,mul_one] at a
  norm_num at a
  rw [a,hd]
  ring

#print axioms cert_o11
#print axioms actual_O
#print axioms ninth_corner
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Head
