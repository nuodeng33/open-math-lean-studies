import FirstPeakMinors

/-! The three bottom slots at a constant pole on the ninth axis. -/

namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Head
open Polynomial OrderedB BRowBridge
open MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 44000
variable {K : Type} [Field K] [CharZero K] (w : RowInput K)

theorem ninth_p6 (ha : w.a=0) (hb : w.b=1) (hd : w.d=w.f*w.g/60) :
    let h := trial (X^32) w 0
    let p := pOf h.Y h.T
    p.coeff 6-p.coeff 8*h.V.coeff 6=(1/3-w.f^2/60+w.f^3/1800)*w.g^2 := by
  have y0 : (u 0).read (word w 0)=w.a := var_read _ (by decide : 0<42)
  have y1 : (u 1).read (word w 0)=w.b := var_read _ (by decide : 1<42)
  have y2 : (u 2).read (word w 0)=w.d := var_read _ (by decide : 2<42)
  have y3 : (u 3).read (word w 0)=w.f := var_read _ (by decide : 3<42)
  have y4 : (u 4).read (word w 0)=w.g := var_read _ (by decide : 4<42)
  have y5 : (u 5).read (word w 0)=0 := var_read _ (by decide : 5<42)
  have a := Expr.eq_of_agrees _ (word_zero w 0) cert_p6
  simp only [formula_p6,Expr.read_mul,Expr.read_add,num_read,actual_P,
    y0,y1,y2,y3,y4,y5,ha,hb,zero_mul,mul_zero,zero_add,add_zero,mul_one] at a
  norm_num at a
  have v := (edges w 0).1
  dsimp only
  rw [v,ha]
  change (pOf ((X:K[X])^32) (prefixT (X^32) w 0)).coeff 6-
    (pOf ((X:K[X])^32) (prefixT (X^32) w 0)).coeff 8*(-2*0)=_
  rw [a,hd]
  ring

theorem ninth_p5 (ha : w.a=0) (hb : w.b=1) (hd : w.d=w.f*w.g/60) :
    let h := trial (X^32) w 0
    let p := pOf h.Y h.T
    p.coeff 5-p.coeff 8*h.V.coeff 5=22-40*w.f/3+5*w.f^2/3+(w.f^2/1800-w.f^3/5400)*w.g^3 := by
  have y0 : (u 0).read (word w 0)=w.a := var_read _ (by decide : 0<42)
  have y1 : (u 1).read (word w 0)=w.b := var_read _ (by decide : 1<42)
  have y2 : (u 2).read (word w 0)=w.d := var_read _ (by decide : 2<42)
  have y3 : (u 3).read (word w 0)=w.f := var_read _ (by decide : 3<42)
  have y4 : (u 4).read (word w 0)=w.g := var_read _ (by decide : 4<42)
  have y5 : (u 5).read (word w 0)=0 := var_read _ (by decide : 5<42)
  have a := Expr.eq_of_agrees _ (word_zero w 0) cert_p5
  have b := Expr.eq_of_agrees _ (word_zero w 0) cert_p8
  simp only [formula_p5,formula_p8,Expr.read_mul,Expr.read_add,num_read,actual_P,
    y0,y1,y2,y3,y4,y5,ha,hb,zero_mul,mul_zero,zero_add,add_zero,mul_one] at a b
  norm_num at a b
  have v := (edges w 0).2.1
  dsimp only
  rw [v,hb]
  change (pOf ((X:K[X])^32) (prefixT (X^32) w 0)).coeff 5-
    (pOf ((X:K[X])^32) (prefixT (X^32) w 0)).coeff 8*(-2*1)=_
  rw [a,b,hd]
  ring

theorem ninth_p3 (ha : w.a=0) (hb : w.b=1) (hd : w.d=w.f*w.g/60) :
    let h := trial (X^32) w 0
    let p := pOf h.Y h.T
    p.coeff 3-p.coeff 8*h.V.coeff 3=(1-2*w.f/3+5*w.f^2/36-17*w.f^3/1800)*w.g^2 := by
  have y0 : (u 0).read (word w 0)=w.a := var_read _ (by decide : 0<42)
  have y1 : (u 1).read (word w 0)=w.b := var_read _ (by decide : 1<42)
  have y2 : (u 2).read (word w 0)=w.d := var_read _ (by decide : 2<42)
  have y3 : (u 3).read (word w 0)=w.f := var_read _ (by decide : 3<42)
  have y4 : (u 4).read (word w 0)=w.g := var_read _ (by decide : 4<42)
  have y5 : (u 5).read (word w 0)=0 := var_read _ (by decide : 5<42)
  have a := Expr.eq_of_agrees _ (word_zero w 0) cert_p3
  simp only [formula_p3,Expr.read_mul,Expr.read_add,num_read,actual_P,
    y0,y1,y2,y3,y4,y5,ha,hb,zero_mul,mul_zero,zero_add,add_zero,mul_one] at a
  norm_num at a
  have v := (subsidiary w 0).1
  dsimp only
  rw [v,ha]
  change (pOf ((X:K[X])^32) (prefixT (X^32) w 0)).coeff 3-
    (pOf ((X:K[X])^32) (prefixT (X^32) w 0)).coeff 8*(10*0*w.b)=_
  rw [a,hd]
  ring

#print axioms ninth_p6
#print axioms ninth_p5
#print axioms ninth_p3
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Head
