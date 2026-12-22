module

public import StructureCompetition.MatrixPolynomial.CriticalErrors
public import StructureCompetition.MatrixPolynomial.GlobalLine

/-! Finite candidate calculation for the extended full-space error.
When there is no successful scalar candidate the value is infinite. -/

@[expose] public section

open scoped ENNReal Matrix.Norms.L2Operator

namespace StructureCompetition.MatrixPolynomial

variable {𝕜 : Type*} [RCLike 𝕜] {n j : ℕ}

/-- The finite global errors are zero or half a positive endpoint separation. -/
theorem critical_global_error (P : OddPosLeadPoly) (hj : 1 ≤ j) :
    let E := globalW (compOutputs (𝕜 := 𝕜) (n := n) P) j
    E = ∞ ∨ E.toReal ∈ criticalHalfGaps P :=
  critical_error_univ P (fun k => Nat.choose (n+k-1) n ≤ j) _
    (fun _ hδ => globalW_le_iff P hδ hj)

/-- A finite subset selected using only scalar endpoint comparisons. -/
def successfulHalfGaps (P : OddPosLeadPoly) (n j : ℕ) : Set ℝ :=
  {δ | δ ∈ criticalHalfGaps P ∧ ∃ hδ : 0 ≤ δ,
    Nat.choose (n + endpointCoverCount (enlargedRanges P δ hδ) ⊥ ⊤ - 1) n ≤ j}

theorem finite_successfulHalfGaps (P : OddPosLeadPoly) (n j : ℕ) :
    (successfulHalfGaps P n j).Finite :=
  (finite_criticalHalfGaps P).subset fun _ h => h.1

/-- An empty candidate set corresponds to an infinite error. In every
other case the least successful candidate is achieved. -/
theorem critical_global_least (P : OddPosLeadPoly) (hj : 1 ≤ j) :
    let E := globalW (compOutputs (𝕜 := 𝕜) (n := n) P) j
    let C := successfulHalfGaps P n j
    (E = ∞ ↔ C = ∅) ∧ (E ≠ ∞ → IsLeast C E.toReal) := by
  intro E C
  have hb (δ : ℝ) (hδ : 0 ≤ δ) :
      E ≤ ENNReal.ofReal δ ↔
        Nat.choose (n + endpointCoverCount (enlargedRanges P δ hδ) ⊥ ⊤ - 1) n ≤ j := by
    rw [← univ_endpointCoverCount]
    exact globalW_le_iff P hδ hj
  have hl (h : E ≠ ∞) : IsLeast C E.toReal := by
    have hm : E.toReal ∈ criticalHalfGaps P :=
      (critical_global_error (𝕜 := 𝕜) (n := n) P hj).resolve_left h
    refine ⟨⟨hm,ENNReal.toReal_nonneg,(hb _ _).mp (ENNReal.ofReal_toReal h).ge⟩,?_⟩
    rintro δ ⟨-,hδ,hd⟩
    exact (ENNReal.le_ofReal_iff_toReal_le h hδ).mp ((hb δ hδ).mpr hd)
  refine ⟨⟨fun h => Set.eq_empty_of_forall_notMem ?_,?_⟩,hl⟩
  · rintro δ ⟨-,hδ,hd⟩
    exact ENNReal.ofReal_lt_top.not_ge (h ▸ (hb δ hδ).mpr hd)
  · intro hc
    by_contra h
    have hm := (hl h).1
    rw [hc] at hm
    exact hm

/-- The infimum over the finite set of successful candidates is ∞ if
the set is empty. No matrix targets or inverse words enter the right side. -/
theorem critical_global_formula (P : OddPosLeadPoly) (hj : 1 ≤ j) :
    globalW (compOutputs (𝕜 := 𝕜) (n := n) P) j =
      sInf (ENNReal.ofReal '' successfulHalfGaps P n j) := by
  let E := globalW (compOutputs (𝕜 := 𝕜) (n := n) P) j
  obtain ⟨he,hl⟩ := critical_global_least (𝕜 := 𝕜) (n := n) P hj
  by_cases h : E = ∞
  · rw [he.mp h,Set.image_empty,sInf_empty]
    exact h
  · have hm : IsLeast (ENNReal.ofReal '' successfulHalfGaps P n j) E := by
      refine ⟨⟨_,(hl h).1,ENNReal.ofReal_toReal h⟩,?_⟩
      rintro _ ⟨r,hr,rfl⟩
      exact (ENNReal.ofReal_toReal h).symm.trans_le (ENNReal.ofReal_le_ofReal ((hl h).2 hr))
    exact hm.csInf_eq.symm

end StructureCompetition.MatrixPolynomial
