module

public import FixedXC.GeometricFacets

/-! Quantifiers for the real vertex and facet questions without worst-case notation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC

/-- Geometric form of the two uniform sublinear bounds. The budget n counts
either listed generators or distinct relative facets of the input. The output
is an actual polytope given by all its vertices. Its facet budget is less than
epsilon times n for every sufficiently large n, uniformly over all inputs. -/
theorem sublinear_projection (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ t : ℕ, 0 < t → ∀ p : Fin t → EuclideanSpace ℝ (Fin d),
      t = n ∨ facetCount (convexHull ℝ (Set.range p)) ≤ n →
      ∃ (l u : ℕ) (q : Fin u → EuclideanSpace ℝ (Fin l))
        (π : EuclideanSpace ℝ (Fin l) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)),
        0 < u ∧ Function.Injective q ∧
        (convexHull ℝ (Set.range q)).extremePoints ℝ = Set.range q ∧
        (facetCount (convexHull ℝ (Set.range q)) : ℝ) < ε * n ∧
        π '' convexHull ℝ (Set.range q) = convexHull ℝ (Set.range p) := by
  obtain ⟨s,hs⟩ := exists_nat_gt (1/ε)
  have hs' : (0:ℝ) < s := lt_trans (by positivity) hs
  refine ⟨threshold (d+1) s + 1,fun n hn t ht p hor => ?_⟩
  have ex : ∃ m : ℕ, s*m ≤ n ∧ HasExtendedFormulation (convexHull ℝ (Set.range p)) m := by
    rcases hor with rfl|hf
    · exact bounded_extensions d s t hn p
    obtain ⟨_,_,h⟩ := presented_of_facet_count p rfl
    obtain ⟨f,b,h'⟩ := h.pad hf
    let _ : NeZero t := ⟨ht.ne'⟩
    exact bounded_extensions_of_inequalities d s n (by omega) _ _ f b
      (Set.range_nonempty p).convexHull ((Set.finite_range p).isCompact_convexHull ℝ).isBounded h'
  obtain ⟨m,hm,h⟩ := ex
  obtain ⟨l,u,q,π,hu,hi,he,hf,hπ⟩ := h.geometric
  refine ⟨l,u,q,π,hu,hi,he,lt_of_le_of_lt (Nat.cast_le.mpr hf) ?_,hπ⟩
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have he' := (div_lt_iff₀ hε).mp hs
  have hm' : (s:ℝ)*m ≤ n := by exact_mod_cast hm
  apply lt_of_mul_lt_mul_left _ hs'.le
  exact hm'.trans_lt (by linarith only [mul_lt_mul_of_pos_right he' hp])

/-- The bounded formulation definition specializes definitionally to the
one from the planar Formal Conjectures statement. -/
theorem plane_iff (P : Set (EuclideanSpace ℝ (Fin 2))) (m : ℕ) :
    HasExtendedFormulation P m ↔ PolygonExtensionComplexity.HasExtendedFormulation P m := Iff.rfl

end FixedXC
