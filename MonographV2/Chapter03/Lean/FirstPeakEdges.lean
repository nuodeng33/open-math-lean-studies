import FirstPeakHead

/-! The leading edges of the specialized neutral section and the two ninth prefixes. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000

open MF25.ReflectionSixthPacket Source Source.Calc RatJet
namespace Head
variable {K : Type} [Field K] [CharZero K] (w : RowInput K) (p : K)

theorem edges :
    let h := trial (X^32) w p
    h.V.coeff 6= -2*w.a ∧ h.V.coeff 5= -2*w.b ∧
    h.W.coeff 2=3*w.a ∧ h.W.coeff 1=3*w.b := by
  have y0 : (u 0).read (word w p)=w.a := var_read _ (by decide : 0<42)
  have y1 : (u 1).read (word w p)=w.b := var_read _ (by decide : 1<42)
  have a := Expr.eq_of_agrees _ (word_zero w p) (by decide +kernel :
    Expr.agrees 0 (slot V 6) (num (-2)*u 0)=true)
  have b := Expr.eq_of_agrees _ (word_zero w p) (by decide +kernel :
    Expr.agrees 0 (slot V 5) (num (-2)*u 1)=true)
  have c := Expr.eq_of_agrees _ (word_zero w p) (by decide +kernel :
    Expr.agrees 0 (slot W 2) (num 3*u 0)=true)
  have d := Expr.eq_of_agrees _ (word_zero w p) (by decide +kernel :
    Expr.agrees 0 (slot W 1) (num 3*u 1)=true)
  simp only [Expr.read_mul,num_read,slot_read,←actual_V w p,←actual_W w p,y0,y1] at a b c d
  norm_num at a b c d
  exact ⟨by rw [neg_mul];exact a,by rw [neg_mul];exact b,c,d⟩

theorem alternatives (hx : w.x=0) (ha : w.a=0) (hb : w.b=1)
    (eq : slopeExpr (X^32) w p=0) : p=0 ∨ p= -40 := by
  have h := (main w 0).1
  have j := (main w 0).2.1
  norm_num [ha,hb] at h j
  rw [trial,prefix_zero _ w hx] at h j
  dsimp only [slopeExpr] at eq
  change hOf ((X:K[X])^32) (sectionT (X^32) w)=0 at h
  change (lOf ((X:K[X])^32) (sectionT (X^32) w)).coeff 3-
    (wOf (X^32) (sectionT (X^32) w)).coeff 2*w.g-
    (wOf (X^32) (sectionT (X^32) w)).coeff 1*w.f=_ at j
  rw [h,j] at eq
  have q : p*(p- -40)=0 := by linear_combination eq
  exact (mul_eq_zero.mp q).imp_right sub_eq_zero.mp

#print axioms edges
#print axioms alternatives
end Head
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
