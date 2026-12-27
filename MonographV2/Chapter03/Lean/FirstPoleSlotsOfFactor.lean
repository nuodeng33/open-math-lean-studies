import FirstPoleFactored

/-! A remainder and the entries from the degree of the divisor
onwards determine the whole polynomial over the given subfield. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2150000
set_option maxRecDepth 20000

open MultiplicationBudget.BReflection.QuarterRank
variable {E : Type} [Field E] [CharZero E] {D : IntermediateField ℚ E}

namespace written

theorem zero_poly (D : IntermediateField ℚ E) : written D 0 := by
  intro i
  rw [coeff_zero]
  exact D.zero_mem

theorem fill {P G : E[X]} (hg : G.Monic) (g : written D G)
    (l : written D (P%ₘG)) (entries : ∀ i, G.natDegree ≤ i → P.coeff i∈D) :
    written D P := by
  let n := G.natDegree
  let N := (X:E[X])^n
  let L := P%ₘN
  let H := N*(P/ₘN)
  have eq : L+H=P := modByMonic_add_div P N
  have d : L.degree < (n : WithBot ℕ) := by
    have k := degree_modByMonic_lt P (monic_X_pow n)
    rw [degree_X_pow] at k
    exact k
  have upper : written D H := by
    intro i
    by_cases t : n ≤ i
    · have z : L.coeff i=0 := coeff_eq_zero_of_degree_lt
        (d.trans_le (by exact_mod_cast t))
      have tr := congrArg (fun F : E[X] => F.coeff i) eq
      change (L+H).coeff i=P.coeff i at tr
      rw [coeff_add,z,zero_add] at tr
      rw [tr]
      exact entries i t
    unfold H N
    rw [coeff_X_pow_mul',ite_eq_right t]
    exact D.zero_mem
  have w := l.sub (upper.divide g hg).2
  have q : L%ₘG=L := (modByMonic_eq_self_iff hg).mpr (by
    rw [degree_eq_natDegree hg.ne_zero];exact d)
  rw [←sub_modByMonic,←eq,add_sub_cancel_right,q] at w
  exact eq ▸ w.add upper

theorem fill_multiple {P G : E[X]} (hg : G.Monic) (g : written D G)
    (d : G∣P) (entries : ∀ i, G.natDegree ≤ i → P.coeff i∈D) :
    written D P := by
  refine fill hg g ?_ entries
  rw [(modByMonic_eq_zero_iff_dvd hg).mpr d]
  exact zero_poly _

#print axioms fill
#print axioms fill_multiple
end written
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
