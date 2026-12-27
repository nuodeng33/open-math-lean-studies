import FirstPeakReduction
import FirstPoleLeading

/-! Scalar and polynomial residues in the original valuation ring. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000

open IsLocalRing MF25.ReflectionSixthPacket Source
variable {K : Type} [Field K] {A : ValuationSubring K}

theorem read_scalar (x : A) : reads A (x:K) (residue A x) :=
  ⟨(A.valuation_le_one_iff _).mpr x.property,red_of x⟩

theorem read_polynomial (P : A[X]) (i : ℕ) :
    reads A ((P.map A.subtype).coeff i) ((P.map (residue A)).coeff i) := by
  rw [coeff_map,coeff_map]
  exact read_scalar _

theorem unit_read {x : K} {a : ResidueField A} (r : reads A x a) (h : a≠0) :
    A.valuation x=1 :=
  r.1.eq_of_not_lt (fun e => h (r.2.symm.trans ((red_vanish r.1).mpr e)))

#print axioms read_scalar
#print axioms read_polynomial
#print axioms unit_read
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
