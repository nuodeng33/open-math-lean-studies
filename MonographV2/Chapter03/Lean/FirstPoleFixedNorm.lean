import FirstPoleHiddenCoeffs

/-! Read the direction after one common rescaling. The field
contains no separate label for the choice of normalization. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2150000
set_option maxRecDepth 20000

open MultiplicationBudget.BReflection.QuarterRank
variable {E : Type} [Field E] [CharZero E]

namespace Tangent.Front
variable (z : Front E)

variable {D : IntermediateField ℚ E}

theorem upper_entries (v : written D z.V) (w : written D z.W) (f : z.L.coeff 3∈D)
    (i : ℕ) (hi : 3 ≤ i) : z.T.coeff i∈D := by
  rw [z.tot,coeff_add]
  apply D.add_mem _ ((v.mul w) i)
  rcases hi.eq_or_lt with e|e
  · rwa [←e]
  rw [coeff_eq_zero_above z.dl e]
  exact D.zero_mem

theorem slopes {u : E} (v : written D z.V) (w : written D z.W)
    (b : u*z.d.coeff 2∈D) (g : u*z.h.coeff 2∈D)
    (n : u*z.h.coeff 1∈D) (m : u*z.h.coeff 0∈D) :
    written D (C u*z.H) ∧ written D (C u*z.d) := by
  have two : (2:E)∈D := by
    rw [show (2:E)=1+1 by ring]
    exact D.add_mem D.one_mem D.one_mem
  have three : (3:E)∈D := by
    rw [show (3:E)=2+1 by ring]
    exact D.add_mem two D.one_mem
  have d : written D (C u*z.d) := by
    apply written.capped ((natDegree_C_mul_le ..).trans z.dd)
    intro i hi
    rw [coeff_C_mul]
    interval_cases i
    · rw [z.third_odd,mul_sub,←mul_assoc, ←mul_div_assoc]
      rw [show u*(2*z.h.coeff 2)=2*(u*z.h.coeff 2) by ring]
      exact D.sub_mem (D.mul_mem b (D.add_mem
        (D.sub_mem (D.add_mem (D.mul_mem (D.neg_mem (v 3)) (w 1)) (v 2)) (w 0))
        (by rw [pow_two];exact D.mul_mem (w 1) (w 1)))) (D.div_mem (D.mul_mem two g) three)
    · rw [z.second_odd,mul_left_comm]
      exact D.mul_mem (D.sub_mem (v 3) (w 1)) b
    exact b
  have k : written D (C u*z.k) := by
    apply written.capped ((natDegree_C_mul_le ..).trans z.dk)
    intro i hi
    rw [show i=0 by omega,coeff_C_mul,z.first_odd,←mul_div_assoc,mul_left_comm u]
    exact D.div_mem (D.mul_mem (D.neg_mem three) b) two
  have h : written D (C u*z.h) := by
    apply written.capped ((natDegree_C_mul_le ..).trans z.dh)
    intro i hi
    rw [coeff_C_mul]
    interval_cases i
    · exact m
    · exact n
    exact g
  refine ⟨?_,d⟩
  rw [z.der,mul_add,mul_add,←mul_assoc,mul_left_comm (C u) z.V]
  exact (h.add (d.mul w)).add (v.mul k)

#print axioms upper_entries
#print axioms slopes
end Tangent.Front
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
