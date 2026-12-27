import FirstPeakHeadSection

/-! The leading three scalar functions, for any two high coordinates.
The dependence on the free prefix cancels in N, and in J+p/2. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Head
open Polynomial OrderedB BRowBridge
open MF25.ReflectionSixthPacket MF25.ReflectionSixthPacket.Source
open MF25.ReflectionSixthPacket.Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 33000
variable {K : Type} [Field K] [CharZero K] (w : RowInput K) (p : K)

theorem main :
    let h := trial (X^32) w p
    h.H=40*w.a*w.b ∧
    h.J=100*w.a^3*w.b-120*w.a*w.b*w.d-20*w.b^3-p/2 ∧
    h.N= -12*w.a^5*w.b-180*w.a^2*w.b^3-200*w.a^3*w.b*w.d+
      40*w.b^3*w.d+120*w.a*w.b*w.d^2-2*w.f*w.g/3 := by
  let z := trial (X^32) w p
  have y0 : (u 0).read (word w p)=w.a := var_read _ (by decide : 0<42)
  have y1 : (u 1).read (word w p)=w.b := var_read _ (by decide : 1<42)
  have y2 : (u 2).read (word w p)=w.d := var_read _ (by decide : 2<42)
  have y3 : (u 3).read (word w p)=w.f := var_read _ (by decide : 3<42)
  have y4 : (u 4).read (word w p)=w.g := var_read _ (by decide : 4<42)
  have y5 : (u 5).read (word w p)=p := var_read _ (by decide : 5<42)
  have a := Expr.eq_of_agrees _ (word_zero w p) cert_h
  have b := Expr.eq_of_agrees _ (word_zero w p) cert_j
  have c := Expr.eq_of_agrees _ (word_zero w p) cert_n
  simp only [formula_h,formula_j,formula_n,Expr.read_mul,Expr.read_add,Expr.read_sub,num_read,
    slot_read,←actual_V w p,←actual_W w p,actual_L w p,actual_P w p,
    y0,y1,y2,y3,y4,y5] at a b c
  norm_num at a b c
  refine ⟨?_,?_,?_⟩
  · change z.V.coeff 3-z.V.coeff 6*z.W.coeff 1-z.V.coeff 5*z.W.coeff 2+
      2*z.W.coeff 2*z.W.coeff 1=_
    exact a
  · change z.L.coeff 3-z.W.coeff 2*w.g-z.W.coeff 1*w.f=_
    unfold z
    rw [b]
    ring
  · change z.V.coeff 4*p-(pOf (X^32) (prefixT (X^32) w p)).coeff 7=_
    unfold z
    rw [c]
    ring

theorem subsidiary :
    let h := trial (X^32) w p
    h.V.coeff 3=10*w.a*w.b ∧ h.V.coeff 4=3*w.a^2-2*w.d ∧
      h.W.coeff 0=3*w.d+3*w.a^2 := by
  have y0 : (u 0).read (word w p)=w.a := var_read _ (by decide : 0<42)
  have y1 : (u 1).read (word w p)=w.b := var_read _ (by decide : 1<42)
  have y2 : (u 2).read (word w p)=w.d := var_read _ (by decide : 2<42)
  have a := Expr.eq_of_agrees _ (word_zero w p) cert_v3
  have b := Expr.eq_of_agrees _ (word_zero w p) cert_v4
  have c := Expr.eq_of_agrees _ (word_zero w p) cert_w0
  simp only [formula_v3,formula_v4,formula_w0,Expr.read_mul,Expr.read_add,num_read,
    slot_read,←actual_V w p,←actual_W w p,y0,y1,y2] at a b c
  norm_num at a b c
  dsimp only
  rw [a,b,c]
  constructor
  · rfl
  constructor <;> ring

#print axioms main
#print axioms subsidiary
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Head
