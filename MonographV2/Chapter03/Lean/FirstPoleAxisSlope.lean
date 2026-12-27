import FirstPoleAxisLength
import FirstPoleAxisQuiet

/-! A large rescaled correction leaves six parameters for the upper entries in the main direction. The other direction needs only five. -/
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

def Dominant : Prop :=
  (z.L.coeff 3=0 ∧ z.h.coeff 2=0 ∧ z.h.coeff 1=0) ∨
  (z.theta=0 ∧ z.h.coeff 1=z.W.coeff 1*z.h.coeff 2+z.k.coeff 0*z.L.coeff 3 ∧
    (z.d.coeff 2=0 → z.h.coeff 2=1 → z.V.coeff 3=2*z.W.coeff 1 ∨ z.toFront.G₀=0))

theorem steep (s : z.Dominant) (b : z.d.coeff 2= -2) :
    (z.h.coeff 2=0 ∧ z.toFront.G₀=0) ∨
      (z.V.coeff 3=2*z.W.coeff 1 ∧ z.toFront.G₀=2*z.L.coeff 3/3) := by
  have t := z.n_slot
  rw [b] at t
  rcases s with ⟨f,g,n⟩|⟨a,n,_⟩
  · rw [f,g,n] at t
    exact Or.inl ⟨g,by linear_combination -t/3⟩
  unfold theta at a
  rw [z.toFront.leading_slope,b] at a
  rw [z.toFront.first_odd,b] at n
  right
  constructor
  · linear_combination -a/5
  linear_combination (n-t)/3

theorem steep_parameters (s : z.Dominant) (b : z.d.coeff 2= -2) :
    ∃ a : E, ∀ D : IntermediateField ℚ E,
      z.W.coeff 0∈D → z.W.coeff 1∈D → z.V.coeff 2∈D → a∈D →
      z.V.coeff 3∈D ∧ z.h.coeff 2∈D ∧ (z.L.coeff 3∈D → z.V.coeff 1∈D) := by
  rcases z.steep s b with ⟨t,x⟩|⟨y,w⟩
  · refine ⟨z.V.coeff 3,?_⟩
    intro D m k c a
    exact ⟨a,by rw [t];exact D.zero_mem,fun _ =>
      z.solve_index a c k m (by rw [x];exact D.zero_mem)⟩
  refine ⟨z.h.coeff 2,?_⟩
  intro D m k c a
  have v : z.V.coeff 3∈D := by rw [y];exact D.mul_mem (num2 D) k
  refine ⟨v,a,fun l => z.solve_index v c k m ?_⟩
  rw [w]
  exact D.div_mem (D.mul_mem (num2 D) l) (num3 D)

theorem dominant_exclusion (s : z.Dominant) (ind : z.independent)
    (ch : z.d.coeff 2= -2 ∨ z.d.coeff 2=0 ∧ z.h.coeff 2=1) : False := by
  rcases ch with b|⟨b,g⟩
  · obtain ⟨y,sel⟩ := z.pivot_pair b
    obtain ⟨a,get⟩ := z.steep_parameters s b
    let x : Fin 15 → E := ![z.W.coeff 0,z.W.coeff 1,z.V.coeff 2,z.L.coeff 2,a,y,z.P.coeff 0,z.P.coeff 1,z.P.coeff 2,z.R.coeff 0,z.R.coeff 1,z.R.coeff 2,z.R.coeff 3,z.R.coeff 4,z.R.coeff 5]
    apply z.fifteen ind x
    intro D all
    obtain ⟨v3,h,fill⟩ := get D (all 0) (all 1) (all 2) (all 4)
    obtain ⟨v,_,_,t,p4⟩ := sel D (all 0) (all 1) h (all 2) v3 (all 3) fill (all 5)
    exact ⟨v,t,z.free_four v (all 6) (all 7) (all 8) p4,
      z.raw_six (all 9) (all 10) (all 11) (all 12) (all 13) (all 14)⟩
  rcases s with ⟨_,k,_⟩|⟨_,_,k⟩
  · exact zero_ne_one (k.symm.trans g)
  exact z.low_obstruction ind b g (k b g)

#print axioms steep
#print axioms dominant_exclusion
end Axis
end Tangent
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
