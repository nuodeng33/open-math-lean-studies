import FirstPeakBaseCoeffs
import FirstPeakEdges

/-! The exact sixth projection at a displacement-dominated pole, with the constant and linear displacements still free. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Wide
open SecondPole
variable {K : Type} [Field K] [CharZero K] (w : RowInput K) (p : K)

theorem sixth_link (a : w.a=0) (b : w.b=0) :
    let d := trial ((X:K[X])^32) w p
    d.T.coeff 6=d.V.coeff 2+w.f := by
  let d := trial ((X:K[X])^32) w p
  have h := zone w p
  obtain ⟨x,_,u,v⟩ := Head.edges w p
  rw [a,mul_zero] at x u
  rw [b,mul_zero] at v
  have q : (trial ((X:K[X])^32) w p).W.coeff 3=0 := h.fourth.prev (by decide)
  have z : (trial ((X:K[X])^32) w p).F=w.f := rfl
  dsimp only
  rw [h.eq,coeff_add,h.L6,mul_comm d.V d.W,
    coeff_window h.fourth.degree.le h.octic.degree.le 6 (by decide)]
  norm_num [divWindow,q,x,u,v,h.fourth.top,z]
  ring

theorem sixth_row (a : w.a=0) (b : w.b=0) :
    let d := trial ((X:K[X])^32) w p
    cut d.V 6 (bottom d 0 0 1 0)= -w.f := by
  let d := trial ((X:K[X])^32) w p
  have h := zone w p
  have x := (Head.edges w p).1
  rw [a,mul_zero] at x
  have e : bottom d 0 0 1 0=X^4*d.V-d.T+C d.P*X^3 := by
    have k : (pOf d.Y d.T).coeff 11=d.P := h.P11
    simp [bottom,lower,quad,J,Q,E,B,k]
    ring
  change cut d.V 6 (bottom d 0 0 1 0)=_
  rw [e,cut,x,mul_zero,sub_zero,coeff_add,coeff_sub,coeff_X_pow_mul',ite_eq_left (by decide),
    coeff_C_mul,coeff_X_pow,ite_eq_right (by decide),sixth_link w p a b]
  change d.V.coeff 2-(d.V.coeff 2+w.f)+d.P*0=_
  ring

#print axioms sixth_link
#print axioms sixth_row
end Wide
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
