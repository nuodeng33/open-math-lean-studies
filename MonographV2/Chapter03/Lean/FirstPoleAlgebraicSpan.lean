import FirstPoleEvenLabels

/-! Allow all algebraic choices over a family of labels. Their
matroid rank is unchanged. We use this to pick monic factors
without counting each of their coefficients as a new parameter. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2150000
set_option maxRecDepth 20000

open MultiplicationBudget.BReflection.QuarterRank
variable {E : Type} [Field E] [CharZero E] {D : IntermediateField ℚ E}

def algSpan (S : Set E) : IntermediateField ℚ E where
  toSubalgebra := (Subalgebra.algebraicClosure (Algebra.adjoin ℚ S) E).restrictScalars ℚ
  inv_mem' _ h := (show IsAlgebraic (Algebra.adjoin ℚ S) _ from h).inv

theorem algSpan_set (S : Set E) :
    (algSpan S : Set E)=(AlgebraicIndependent.matroid ℚ E).closure S := by
  rw [AlgebraicIndependent.matroid_closure_eq]
  rfl

theorem algSpan_superset (S : Set E) : S⊆(algSpan S : Set E) := by
  rw [algSpan_set]
  exact (AlgebraicIndependent.matroid ℚ E).subset_closure _ (by simp)

theorem algSpan_integral {S : Set E} {x : E} (h : IsIntegral (algSpan S) x) :
    x∈algSpan S := by
  have hx : IsAlgebraic (Subalgebra.algebraicClosure (Algebra.adjoin ℚ S) E) x :=
    h.isAlgebraic
  exact hx.restrictScalars (Algebra.adjoin ℚ S)

theorem algSpan_few {S : Set E} {n : ℕ} {x : Fin n → E} (hi : AlgebraicIndependent ℚ x)
    (h : ∀ i, x i∈algSpan S) :
    (n : ℕ∞) ≤ trRank S := by
  have g : (n : ℕ∞) ≤ trRank (algSpan S : Set E) :=
    readout_rank hi (fun i => IntermediateField.subset_adjoin ℚ _ (h i))
  rw [algSpan_set, trRank, Matroid.eRk_closure_eq] at g
  exact g

theorem algSpan_mono {S T : Set E} (h : S⊆(algSpan T : Set E)) :
    algSpan S ≤ algSpan T := by
  change (algSpan S : Set E) ⊆ (algSpan T : Set E)
  rw [algSpan_set,algSpan_set]
  rw [algSpan_set] at h
  have t := (AlgebraicIndependent.matroid ℚ E).closure_subset_closure h
  rwa [Matroid.closure_closure] at t

#print axioms algSpan_integral
#print axioms algSpan_few
#print axioms algSpan_mono
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
