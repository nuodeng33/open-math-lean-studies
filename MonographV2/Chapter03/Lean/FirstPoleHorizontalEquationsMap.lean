import FirstPoleHorizontalQuotientMap

/-! All equations for the rescaled horizontal chart from the actual rows. Neither of the two quotients is specialized at its leading point. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 6570000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

namespace Horizontal

open Linear

namespace FiberRows
variable [CharZero K] {A : ValuationSubring K} {a : FiberRows K}

variable (h : a.Main A)
include h

theorem Main.basic_columns :
    let w := a.point
    w.k=3*w.d*w.x+2*w.q*w.f+w.q*w.d*w.k₀ ∧
    w.l=3*w.d+2*w.q+w.q*w.d*w.l₀ ∧
    w.h=4*w.d^2*w.x+w.q*(2*w.j-w.p)-w.a*w.q*w.d*w.t := by
  intro w
  obtain ⟨z,_,_,_,x,e⟩ := h.scales
  obtain ⟨s,t,u⟩ := scale_columns h.win h.five (u:=a.x) (b:=a.g) x e
  change kCol a.V a.W=3*(a.z*a.s)+2*a.q*a.F+a.z*a.K₀ at s
  change a.lambdaRatio=3*a.d+2*a.q+a.z*a.L₀ at t
  change w.h=4*(a.z*a.s)*a.d+a.q*(2*w.j-w.p)-a.z*w.t at u
  change kCol a.V a.W=3*a.d*a.x+2*a.q*a.F+a.q*a.d*(a.δ*a.K₀) ∧
    a.lambdaRatio=3*a.d+2*a.q+a.q*a.d*(a.δ*a.L₀) ∧
    w.h=4*a.d^2*a.x+a.q*(2*w.j-w.p)-a.δ*a.q*a.d*w.t
  rw [x,z] at s
  rw [z] at t
  rw [x,z] at u
  exact ⟨by linear_combination s,by linear_combination t,by linear_combination u⟩

theorem Main.seventh :
    let w := a.point
    w.m=w.d*(w.x+w.f)+w.q*(4*w.f+w.n)+w.q*w.d*w.m₀ := by
  intro w
  obtain ⟨z,_,_,_,x,_⟩ := h.scales
  have c := (errors h.win).2
  unfold seventhError at c
  rw [h.five,div_self h.win.ne,mul_one,mul_one] at c
  have r : w.m=(w.l-2*w.d)*w.f+w.k+w.q*w.n-2*(a.z*a.s)+a.z*a.B := by
    dsimp only [w,point,Point.m,lambdaRatio,F,q,d,B]
    linear_combination c+kCol a.V a.W*h.win.inv
  obtain ⟨i,j,_⟩ := h.basic_columns
  rw [x,z] at r
  have e : w.q*w.d*w.m₀=w.q*w.d*(w.k₀+w.l₀*w.f)+a.δ*a.q*a.d*a.B := by
    dsimp only [w,point]
    ring
  rw [r,i,j,e]
  dsimp only [w,point]
  ring

theorem Main.tenth :
    let w := a.point
    w.x=w.f-w.v*w.d^2+w.q*w.d*w.r+w.d^2*w.x^2*w.s := by
  intro w
  obtain ⟨z,_,_,_,x,_⟩ := h.scales
  let m := -(e10 a.T a.V a.W a.P a.O a.z (a.z*a.s) (a.z*a.r)+
    a.x*offset a.T a.V a.W a.P a.O a.z (a.z*a.s) (a.z*a.r) a.ω)
  have e : a.x=a.F-a.ω^2*a.d^2+a.z*m+(a.z*a.s)^2*w.s :=
    (displacement_identity h.win h.five h.ex).2.1
  rw [x,z] at e
  change a.x=a.F-a.ω^2*a.d^2+a.q*a.d*(a.δ*m)+a.d^2*a.x^2*w.s
  linear_combination e

theorem Main.eleventh :
    let w := a.point
    w.q*w.p=2*w.d^2*w.x+w.a*w.q*w.d*(w.n+w.d*w.y) := by
  intro w
  obtain ⟨z,_,_,_,x,_⟩ := h.scales
  let m := a.O.coeff 11/a.ω
  have e : a.q*w.p=a.z*(w.n+a.z*m+(a.z*a.s)*w.p*a.k)+2*(a.z*a.s)*a.d :=
    eleventh_scaled h.win
  rw [x,z] at e
  change a.q*w.p=2*a.d^2*a.x+a.δ*a.q*a.d*(w.n+a.d*(a.δ*a.q*m+a.x*w.p*a.k))
  linear_combination e

theorem Main.equations : a.point.Equations := by
  obtain ⟨k,l,j⟩ := h.basic_columns
  exact ⟨h.j,h.p,h.tenth,h.eleventh,k,l,h.seventh,j,h.second,h.six,h.three⟩

#print axioms Main.basic_columns
#print axioms Main.seventh
#print axioms Main.tenth
#print axioms Main.eleventh
#print axioms Main.equations
end FiberRows
end Horizontal
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
