import FirstPoleAxisPieces

/-! Resolve the two integral corrections. The leading variation determines which high product gives the missing coefficients. -/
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

theorem known_main_M (b : z.d.coeff 2= -2) (g : z.Over D)
    (p4 : z.P.coeff 4∈D) (p2 : z.P.coeff 2∈D) : written D z.M := by
  obtain ⟨m2,m1⟩ := z.main_upper b
  have hm2 : z.M.coeff 2∈D := by rw [m2];exact D.neg_mem p4
  have hm1 : z.M.coeff 1∈D := by rw [m1];exact D.mul_mem (D.sub_mem (g.w 1) (g.v 3)) p4
  have p3 : z.P.coeff 3∈D := by rw [z.proj 3 (by decide)];exact D.mul_mem p4 (g.v 3)
  have hm0 : z.M.coeff 0∈D := by
    rw [eq_neg_of_add_eq_zero_right z.balance6.symm]
    exact D.neg_mem (D.add_mem (D.add_mem (D.add_mem (D.add_mem
      (D.mul_mem (g.dir 2) p4) (D.mul_mem (g.dir 3) p3))
      (D.mul_mem (g.dir 4) p2)) (D.mul_mem (g.t 4) hm2)) (D.mul_mem (g.t 5) hm1))
  apply written.capped z.smallM
  intro i hi
  interval_cases i
  · exact hm0
  · exact hm1
  exact hm2

namespace Quiet
variable {z} (u : Quiet z)

theorem main_pass (b : z.d.coeff 2= -2) (g : z.Over D)
    (p4 : z.P.coeff 4∈D) (p2 : z.P.coeff 2∈D)
    (U : written D u.U) (y : u.u∈D) (n : written D u.n) :
    written D z.P ∧ written D u.q := by
  have m := z.known_main_M b g p4 p2
  have h : z.H.natDegree=4 :=
    natDegree_eq_of_le_of_coeff_ne_zero z.da (by rw [(z.main_k b).1];exact one_ne_zero)
  have p : written D z.P := by
    refine z.read_product g m ?_
    intro i hi
    rw [h] at hi
    refine u.forward g U y n i (by omega) ?_
    have lo : (z.d*u.q).natDegree≤3 := natDegree_mul_le.trans (add_le_add z.dd u.dq)
    rw [coeff_eq_zero_above lo (by omega)]
    exact D.zero_mem
  have deg : z.d.natDegree=2 :=
    natDegree_eq_of_le_of_coeff_ne_zero z.dd (by rw [b];norm_num)
  refine ⟨p,u.back g U y n ?_ (z.odd_of_known g m p)⟩
  omega

theorem low_pass (b : z.d.coeff 2=0) (h : z.h.coeff 2=1) (g : z.Over D) (p4 : z.P.coeff 4∈D)
    (U : written D u.U) (y : u.u∈D) (n : written D u.n) (q : written D u.q) :
    written D z.P := by
  obtain ⟨_,_,_,m2,m1,m0⟩ := z.lower_rows b h
  have m : written D z.M := by
    apply written.capped z.smallM
    intro i hi
    interval_cases i
    · rw [m0]
      exact D.div_mem (D.neg_mem p4) (num3 D)
    · rw [m1]
      exact D.zero_mem
    rw [m2]
    exact D.zero_mem
  have hi : 2 ≤ z.H.natDegree := by
    refine le_natDegree_of_ne_zero ?_
    rw [(z.low_direction b h).2.2.2.2.2.2.2.1]
    norm_num
  exact z.read_product g m (fun i l => u.forward g U y n i (by omega) ((g.d.mul q) i))

#print axioms main_pass
#print axioms low_pass
end Quiet
end Axis
end Tangent
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
