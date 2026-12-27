import FirstPoleAxisField
import FirstPoleAxisQuiet
import FirstPoleFixedNorm

/-! Once the leading two odd entries are known, the normalized tangent and the linear term of the reduced quotient are known. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

open MultiplicationBudget.BReflection.QuarterRank
variable {E : Type} [Field E] [CharZero E]

namespace Tangent

namespace Axis
variable (z : Axis E)

variable {D : IntermediateField ℚ E}

structure Over (D : IntermediateField ℚ E) : Prop where
  v : written D z.V
  w : written D z.W
  l : written D z.L
  t : written D z.T
  h : written D z.h
  d : written D z.d
  dir : written D z.H
  k : z.k.coeff 0∈D
  angle : z.theta∈D

theorem over_of_known (v : written D z.V) (w : written D z.W) (l : written D z.L)
    (t : written D z.T) (b : z.d.coeff 2∈D) (g : z.h.coeff 2∈D) : z.Over D := by
  have a : z.V.coeff 3∈D := v 3
  have c : z.V.coeff 2∈D := v 2
  have j : z.V.coeff 1∈D := v 1
  have e : z.V.coeff 0∈D := v 0
  have k : z.W.coeff 1∈D := w 1
  have m : z.W.coeff 0∈D := w 0
  have f : z.L.coeff 3∈D := l 3
  have i : z.L.coeff 2∈D := l 2
  have n : z.h.coeff 1∈D := by
    rw [z.n_slot]
    unfold Front.G₀ Front.intercept
    rw [pow_succ _ 2,pow_two]
    repeat' first
      | assumption
      | exact num2 D
      | exact num3 D
      | apply D.add_mem
      | apply D.sub_mem
      | apply D.div_mem
      | apply D.mul_mem
      | apply D.neg_mem
  have y : z.h.coeff 0∈D := by
    rw [z.m_slot,pow_two,pow_two]
    repeat' first
      | assumption
      | exact num2 D
      | exact num3 D
      | apply D.add_mem
      | apply D.sub_mem
      | apply D.div_mem
      | apply D.mul_mem
      | apply D.neg_mem
  have h : written D z.h := by
    apply written.capped z.dh
    intro x hx
    interval_cases x
    · exact y
    · exact n
    exact g
  have s := z.toFront.slopes (u:=1) v w (by rw [one_mul];exact b)
    (by rw [one_mul];exact g) (by rw [one_mul];exact n) (by rw [one_mul];exact y)
  rw [map_one,one_mul,one_mul] at s
  have K : z.k.coeff 0∈D := by
    rw [z.toFront.first_odd]
    exact D.div_mem (D.mul_mem (D.neg_mem (num3 D)) b) (num2 D)
  refine ⟨v,w,l,t,h,s.2,s.1,K,?_⟩
  exact D.add_mem (D.sub_mem (D.sub_mem (s.2 1) (D.mul_mem a K)) (D.mul_mem b k))
    (D.mul_mem (D.mul_mem (num2 D) k) K)

namespace Quiet
variable {z} (u : Quiet z)
theorem control (g : z.Over D) (a : u.U.coeff 2∈D) (p : u.U.coeff 0∈D)
    (x : u.n.coeff 0∈D) : written D u.U ∧ u.u∈D ∧ written D u.n := by
  refine ⟨written.capped u.du ?_,?_,written.capped u.dn ?_⟩
  · intro i hi
    interval_cases i
    · exact p
    · rw [u.middle]
      exact D.mul_mem a (D.sub_mem (g.v 3) (g.w 1))
    exact a
  · rw [u.slope]
    exact D.mul_mem a (D.sub_mem (g.d 2) g.k)
  intro i hi
  interval_cases i
  · exact x
  rw [u.n_top]
  exact D.mul_mem a g.angle

theorem even_mem (g : z.Over D) (U : written D u.U) (q : written D u.q)
    (s0 : u.s.coeff 0∈D) (s1 : u.s.coeff 1∈D) (s2 : u.s.coeff 2∈D) :
    written D z.R := by
  have w : written D u.s := by
    apply written.capped u.ds
    intro i hi
    interval_cases i
    · exact s0
    · exact s1
    exact s2
  have y := (w.add (g.v.mul q)).sub (g.l.mul U)
  rwa [←u.even, add_sub_cancel_right] at y

#print axioms control
#print axioms even_mem
end Quiet
#print axioms over_of_known
end Axis
end Tangent
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
