import FirstPoleTangentPull
import FirstPoleSectorLabels

/-! No restricted tangent at an integral last factor can produce
all sixteen independent even labels. This implication includes
every possible gcd of the factor and its variation. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2150000
set_option maxRecDepth 20000

open MultiplicationBudget.BReflection.QuarterRank
variable {E : Type} [Field E] [CharZero E]

namespace Tangent.Front
variable (z : Front E)

theorem ordinary_exclusion {P R Z : E[X]} {ρ : E}
    (r : z.Restricted) (nd : 0<z.H.natDegree) (np : P.natDegree≤5)
    (pr : ∀ i, 2 < i → R.coeff i=R.coeff 4*z.V.coeff i)
    (rel : z.T∣z.H*P+C (R.coeff 4)*z.d+C ρ)
    (eq : Z=R+z.T*P+z.T*z.T*z.V)
    (ind : AlgebraicIndependent ℚ (fun i : Fin 16 => Z.coeff i.val)) : False := by
  obtain ⟨u,a,nu,pack⟩ := z.seven_inputs r nd
  let x : Fin 11 → E :=
    ![z.V.coeff 0,z.V.coeff 1,z.V.coeff 2,z.W.coeff 0,z.W.coeff 1,a,u*z.h.coeff 0,
      R.coeff 0,R.coeff 1,R.coeff 2,R.coeff 4]
  let D := algSpan (Set.range x)
  have all (i : Fin 11) : x i∈D := algSpan_superset _ ⟨i,rfl⟩
  obtain ⟨top,v,h,d⟩ := pack D (all 0) (all 1) (all 2) (all 3) (all 4) (all 5) (all 6)
  have o : R.coeff 4∈D := all 10
  have wr : written D R := by
    refine written.quadratics o v pr ?_
    intro i hi
    interval_cases i
    · exact all 7
    · exact all 8
    exact all 9
  have wj : written D (C u*(C (R.coeff 4)*z.d)) := by
    rw [mul_left_comm]
    exact (written.const o).mul d
  have nz : C u*z.H≠0 := mul_ne_zero (C_ne_zero.mpr nu) (fun e => by
    rw [e,natDegree_zero] at nd
    exact lt_irrefl _ nd)
  exact exclude_labels z.mt z.dt nz ((natDegree_C_mul_le ..).trans z.da) np
    (scaled_direction u rel) eq ind x top v wr h wj

#print axioms ordinary_exclusion
end Tangent.Front
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
