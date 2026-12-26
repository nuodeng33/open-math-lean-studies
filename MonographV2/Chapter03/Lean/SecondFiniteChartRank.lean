import QuarterRankGeometry
import SixthRatSparse
import Mathlib.Algebra.MvPolynomial.Monad

namespace MultiplicationBudget.BReflection.QuarterRank
open MF25.ReflectionSixthPacket.RatJet
noncomputable section
variable {E:Type} [Field E] [Algebra ℚ E]

/-- Every checked sparse literal in known coordinates belongs to the same
intermediate field; this lemma needs no independence of the auxiliary variables. -/
theorem secondSparseMonomial_mem (K:IntermediateField ℚ E) (x:ℕ→E)
    (hx:∀ j,x j∈K) : ∀ p:SparseDigits,sparseEval x p∈K
  | [] => K.one_mem
  | (j,d)::p => K.mul_mem (pow_mem (hx j) d) (secondSparseMonomial_mem K x hx p)

theorem secondSparseRow_mem (K:IntermediateField ℚ E) (x:ℕ→E)
    (hx:∀ j,x j∈K) : ∀ p:SparseRatRows,evalSparseRows x p∈K
  | [] => K.zero_mem
  | (m,c)::p => K.add_mem
      (K.mul_mem (K.algebraMap_mem c) (secondSparseMonomial_mem K x hx m))
      (secondSparseRow_mem K x hx p)

/-- If all original labels are recovered in fewer generators,
the chart cannot dominate the independent target. -/
theorem secondChart_rank_contradiction {n k:ℕ} (a:Fin n→E) (z:Fin k→E)
    (ha:AlgebraicIndependent ℚ a)
    (hrec:∀ j,a j∈IntermediateField.adjoin ℚ (Set.range z))
    (hsmall:k<n) : False := by
  have h := (readout_rank ha hrec).trans (rank_range_le z)
  exact (not_lt_of_ge h) (by exact_mod_cast hsmall)

/-- With the same number of generators, any nonzero polynomial relation
in the survivors already contradicts domination. -/
theorem secondChart_relation_contradiction {n k:ℕ} (a:Fin n→E) (z:Fin k→E)
    (ha:AlgebraicIndependent ℚ a)
    (hrec:∀ j,a j∈IntermediateField.adjoin ℚ (Set.range z))
    (hsize:k≤n) (p:MvPolynomial (Fin k) ℚ) (hp:p≠0)
    (hzero:MvPolynomial.aeval z p=0) : False := by
  have hd : ¬AlgebraicIndependent ℚ z := by
    intro hz
    apply hp
    exact hz (hzero.trans (map_zero _).symm)
  have h := (readout_rank ha hrec).trans_lt (rank_range_dep z hd)
  exact (not_lt_of_ge (show (k:ℕ∞)≤n by exact_mod_cast hsize)) h

/-- Exact original constant-pivot substitution. If the pivot row vanishes,
the formal substitution is the identity at the chosen point, regardless
of the other remaining coordinates. This is the sound step in `system`. -/
theorem secondPivot_preserves {k:ℕ} (z:Fin k→E)
    (j:Fin k) (p r:MvPolynomial (Fin k) ℚ) (cp:ℚ)
    (hp:MvPolynomial.aeval z p=0) :
    MvPolynomial.aeval z
      (MvPolynomial.aeval
        (Function.update MvPolynomial.X j
          (MvPolynomial.X j-MvPolynomial.C cp⁻¹*p)) r)
      =MvPolynomial.aeval z r := by
  rw [MvPolynomial.comp_aeval_apply]
  have h : (fun i => MvPolynomial.aeval z (Function.update MvPolynomial.X j
      (MvPolynomial.X j-MvPolynomial.C cp⁻¹*p) i))=z:=by
    funext i
    by_cases hi:i=j
    · subst i; simp [hp]
    · simp [Function.update_of_ne hi]
  rw [h]

#print axioms secondSparseRow_mem
#print axioms secondChart_rank_contradiction
#print axioms secondChart_relation_contradiction
#print axioms secondPivot_preserves
end
end MultiplicationBudget.BReflection.QuarterRank
