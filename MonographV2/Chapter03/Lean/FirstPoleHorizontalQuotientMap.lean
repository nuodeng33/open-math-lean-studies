import FirstPoleHorizontalOriginMap

/-! Eliminate the same fifth coefficient in the sixth and the mixed quotient. The inverse of the common displacement factor follows from the original gain equation. -/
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

theorem Main.scales :
    a.z=a.δ*a.q*a.d ∧ a.d≠0 ∧ a.q≠0 ∧ reads A a.δ 2 ∧
    a.z*a.s=a.d*a.x ∧ a.z*a.g=2*a.q*a.d := by
  obtain ⟨z,e⟩ := shift_rate h.win h.five h.ex
  obtain ⟨q,d,_⟩ := nonzero h.win h.five h.ex
  refine ⟨z,d,q,e,(displacement_identity h.win h.five h.ex).1,?_⟩
  unfold g gain FiberRows.d
  ring

theorem Main.actual_shifts :
    a.s=a.x/(a.δ*a.q) ∧ a.r/a.ω=1/(a.δ*a.q) := by
  obtain ⟨z,nd,_,_,x,_⟩ := h.scales
  have p : a.δ*a.q≠0 := by
    intro r
    have c := h.win.inv_ne
    exact c (by rw [z,r,zero_mul])
  constructor
  · apply (eq_div_iff p).mpr
    apply mul_left_cancel₀ nd
    rw [z] at x
    linear_combination x
  apply (eq_div_iff p).mpr
  apply mul_left_cancel₀ nd
  calc
    _ = a.z*a.r/a.ω := by rw [z];ring
    _ = a.d*1 := (mul_one _).symm

theorem Main.six :
    let w := a.point
    0=w.c₆-w.α*(w.a₆+w.errX/(w.a*w.q))-w.α^2*w.b₆+w.α^3*w.errK := by
  intro w
  have f := h.low.five
  rw [h.five,div_self h.win.ne,one_mul] at f
  obtain ⟨i,j⟩ := h.actual_shifts
  have e := h.low.six
  rw [i] at e
  rw [j] at f
  dsimp only [w,point,Point.errX,Point.errK,sixth,F,lambdaRatio]
  linear_combination e-a.L.coeff 6*f

theorem Main.three :
    let w := a.point
    0=w.c₃-w.α*(w.a₃+w.errM/(w.a*w.q))-w.α^2*w.b₃+
      w.α^3*(2*w.k*w.l-w.h-w.m*w.l) := by
  intro w
  have f := h.low.five
  rw [h.five,div_self h.win.ne,one_mul] at f
  obtain ⟨i,j⟩ := h.actual_shifts
  have e := h.low.three
  rw [i,j] at e
  rw [j] at f
  dsimp only [w,point,Point.errM,Point.m,third,J,lambdaRatio]
  linear_combination e-(adjustedJ a.W a.L/a.ω-a.P.coeff 11/a.ω)*f

omit [CharZero K] in
theorem Main.second :
    let w := a.point
    w.b₃=w.l*w.b₆-(w.k+w.l*w.f-w.m)*w.n₅-w.h*w.r₃ := by
  intro w
  have e : mixedRow a.W a.N=lambdaCol a.V a.W*a.N.coeff 6+
      kCol a.V a.W*a.N.coeff 5+adjustedH a.V a.W*
        (kCol a.V a.W*(a.V.coeff 6-a.W.coeff 2)+a.V.coeff 4-a.W.coeff 0) := by
    rw [h.n]
    exact (second_slots h.win.oct h.win.quart a.L).2
  dsimp only [w,point,Point.m,k,sixth,third,J,lambdaRatio]
  rw [e]
  ring

#print axioms Main.scales
#print axioms Main.actual_shifts
#print axioms Main.second
#print axioms Main.six
#print axioms Main.three
end FiberRows
end Horizontal
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
