import FirstPoleAxisField

/-! Counting parameters in the two normalized charts. Six unconstrained slots are reserved for the even remainder. -/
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

def objective := z.R+z.T*z.P+z.T*z.T*z.V
def independent := AlgebraicIndependent ℚ (fun i : Fin 16 => z.objective.coeff i.val)

theorem fifteen (ind : z.independent) (x : Fin 15 → E)
    (data : let D := IntermediateField.adjoin ℚ (Set.range x)
            (∀ i, x i∈D) → written D z.V ∧ written D z.T ∧ written D z.P ∧ written D z.R) :
    False := by
  obtain ⟨v,t,p,r⟩ := data (fun i => IntermediateField.subset_adjoin ℚ _ ⟨i,rfl⟩)
  have all := (r.add (t.mul p)).add ((t.mul t).mul v)
  have b := (readout_rank ind (fun i => all i.val)).trans (rank_range_le x)
  exact (by decide : ¬ (16:ℕ∞)≤15) b

theorem raw_six {D : IntermediateField ℚ E}
    (r0 : z.R.coeff 0∈D) (r1 : z.R.coeff 1∈D) (r2 : z.R.coeff 2∈D)
    (r3 : z.R.coeff 3∈D) (r4 : z.R.coeff 4∈D) (r5 : z.R.coeff 5∈D) : written D z.R := by
  apply written.capped z.dr
  intro i hi
  interval_cases i
  · exact r0
  · exact r1
  · exact r2
  · exact r3
  · exact r4
  exact r5

theorem free_four {D : IntermediateField ℚ E} (v : written D z.V)
    (p0 : z.P.coeff 0∈D) (p1 : z.P.coeff 1∈D) (p2 : z.P.coeff 2∈D) (p4 : z.P.coeff 4∈D) :
    written D z.P := by
  apply written.quadratics p4 v z.proj
  intro i hi
  interval_cases i
  · exact p0
  · exact p1
  exact p2

theorem solve_index {D : IntermediateField ℚ E}
    (a : z.V.coeff 3∈D) (c : z.V.coeff 2∈D) (k : z.W.coeff 1∈D) (m : z.W.coeff 0∈D)
    (h : z.toFront.G₀∈D) : z.V.coeff 1∈D := by
  have d : z.V.coeff 1=z.V.coeff 3*z.W.coeff 0-z.V.coeff 3*z.W.coeff 1^2+z.V.coeff 2*z.W.coeff 1-2*z.W.coeff 0*z.W.coeff 1+z.W.coeff 1^3-z.toFront.G₀ := by
    unfold Front.G₀ Front.intercept
    ring
  rw [d,pow_succ _ 2,pow_two]
  exact D.sub_mem (D.add_mem (D.sub_mem (D.add_mem (D.sub_mem
    (D.mul_mem a m) (D.mul_mem a (D.mul_mem k k))) (D.mul_mem c k))
    (D.mul_mem (D.mul_mem (num2 D) m) k)) (D.mul_mem (D.mul_mem k k) k)) h

theorem low_obstruction (ind : z.independent) (b : z.d.coeff 2=0) (g : z.h.coeff 2=1)
    (constraint : z.V.coeff 3=2*z.W.coeff 1 ∨ z.toFront.G₀=0) : False := by
  classical
  let y := if z.V.coeff 3=2*z.W.coeff 1 then z.V.coeff 1 else z.V.coeff 3
  let x : Fin 15 → E := ![z.V.coeff 0,z.V.coeff 2,z.W.coeff 0,z.W.coeff 1,y,z.P.coeff 0,z.P.coeff 1,z.P.coeff 2,z.P.coeff 4,z.R.coeff 0,z.R.coeff 1,z.R.coeff 2,z.R.coeff 3,z.R.coeff 4,z.R.coeff 5]
  apply z.fifteen ind x
  intro D all
  have t : y∈D := all 4
  have pair : z.V.coeff 1∈D ∧ z.V.coeff 3∈D := by
    by_cases e : z.V.coeff 3=2*z.W.coeff 1
    · rw [e]
      exact ⟨by simpa only [y,ite_eq_left e] using t,D.mul_mem (num2 D) (all 3)⟩
    have a : z.V.coeff 3∈D := by simpa only [y,ite_eq_right e] using t
    exact ⟨z.solve_index a (all 1) (all 3) (all 2)
      (by rw [constraint.resolve_left e];exact D.zero_mem),a⟩
  obtain ⟨v,_,_,s⟩ := z.low_data b g (all 0) pair.1 (all 1) pair.2 (all 2) (all 3)
  exact ⟨v,s,z.free_four v (all 5) (all 6) (all 7) (all 8),
    z.raw_six (all 9) (all 10) (all 11) (all 12) (all 13) (all 14)⟩

#print axioms fifteen
#print axioms solve_index
#print axioms low_obstruction
end Axis
end Tangent
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
