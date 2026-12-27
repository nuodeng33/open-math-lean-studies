import FirstPeakPoleRows
import FirstPeakMinors

/-! At a tenth head, a surviving G and a constant pole require a specific quadratic extension. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000

open MF25.ReflectionSixthPacket Source Source.Calc RatJet
namespace Head
variable {K : Type} [Field K] [CharZero K] (w : RowInput K)
    (ha : w.a=1) (hb : w.b=0)

include ha hb in
theorem tenth_lower (hf : w.f=0) :
    let h := trial (X^32) w 0
    let p := pOf h.Y h.T
    p.coeff 5=(2*w.d^2-6*w.d-4/3)*w.g ∧
    p.coeff 3=(146*w.d/3-34*w.d^2)*w.g := by
  have y0 : (u 0).read (word w 0)=1 := (var_read _ (by decide : 0<42)).trans ha
  have y1 : (u 1).read (word w 0)=0 := (var_read _ (by decide : 1<42)).trans hb
  have y2 : (u 2).read (word w 0)=w.d := var_read _ (by decide : 2<42)
  have y3 : (u 3).read (word w 0)=0 := (var_read _ (by decide : 3<42)).trans hf
  have y4 : (u 4).read (word w 0)=w.g := var_read _ (by decide : 4<42)
  have y5 : (u 5).read (word w 0)=0 := var_read _ (by decide : 5<42)
  have a := Expr.eq_of_agrees _ (word_zero w 0) cert_p5
  have b := Expr.eq_of_agrees _ (word_zero w 0) cert_p3
  simp only [formula_p5,formula_p3,Expr.read_mul,Expr.read_add,num_read,actual_P w 0,
    y0,y1,y2,y3,y4,y5,zero_mul,mul_zero,zero_add,add_zero,mul_one] at a b
  norm_num at a b
  change (pOf ((X:K[X])^32) (prefixT (X^32) w 0)).coeff 5=_ ∧
    (pOf ((X:K[X])^32) (prefixT (X^32) w 0)).coeff 3=_
  rw [a,b]
  constructor <;> ring

include ha hb in
theorem tenth_discriminant (hg : w.g≠0) (h : PoleRows w) : 30*w.d^2-50*w.d-3=0 := by
  obtain ⟨_,_,n,_,l5,low⟩ := h
  have j := (main w 0).2.1
  have e := (main w 0).2.2
  rw [n,hb] at e
  have z : w.f*w.g=0 := by linear_combination 3*e/2
  have f := (mul_eq_zero.mp z).resolve_right hg
  obtain ⟨_,v5,k,_⟩ := edges w 0
  have v3 := (subsidiary w 0).1
  have l3 : (trial ((X:K[X])^32) w 0).L.coeff 3=3*w.g := by
    change (trial ((X:K[X])^32) w 0).L.coeff 3-
      (trial (X^32) w 0).W.coeff 2*w.g-(trial (X^32) w 0).W.coeff 1*w.f=_ at j
    rw [k,ha,hb,f] at j
    linear_combination j
  obtain ⟨p5,p3⟩ := tenth_lower w ha hb f
  have a := low 5 (by decide)
  have b := low 3 (by decide)
  rw [p5,l5,v5,hb] at a
  rw [p3,l3,v3,hb] at b
  have q : (30*w.d^2-50*w.d-3)*w.g=0 := by linear_combination 9*a/4-3*b/4
  exact (mul_eq_zero.mp q).resolve_right hg

#print axioms tenth_lower
#print axioms tenth_discriminant
end Head
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
