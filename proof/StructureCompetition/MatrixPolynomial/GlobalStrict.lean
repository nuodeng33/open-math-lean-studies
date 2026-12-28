module

public import StructureCompetition.MatrixPolynomial.Main

/-! The strict turning points and the finite-step stable locus in
MATRIX-POLYNOMIAL §1. A stationary inflection does not cut a branch. -/

@[expose] public section

open Polynomial Filter
open scoped Topology Matrix.Norms.L2Operator

namespace StructureCompetition.MatrixPolynomial

/-- Strict local minimum or maximum, tested in a punctured neighborhood. -/
def StrictTurningPoint (P : OddPosLeadPoly) (x : ℝ) : Prop :=
  (∀ᶠ y in 𝓝[≠] x, P.p.eval x < P.p.eval y) ∨
  (∀ᶠ y in 𝓝[≠] x, P.p.eval y < P.p.eval x)

/-- Every fiber of the nonconstant polynomial is finite, so weak and
strict local extrema agree. -/
theorem isLocalExtr_iff_strictTurningPoint (P : OddPosLeadPoly) (x : ℝ) :
    IsLocalExtr P.p.eval x ↔ StrictTurningPoint P x := by
  have hne : P.p - C (P.p.eval x) ≠ 0 := by
    intro h
    have he := P.degree_pos
    rw [sub_eq_zero.mp h,natDegree_C] at he
    exact lt_irrefl _ he
  have hf : ∀ᶠ y in 𝓝[≠] x, P.p.eval x ≠ P.p.eval y := by
    filter_upwards [(finite_setOfPred_isRoot hne).eventually_cofinite_notMem.filter_mono
      (nhdsNE_le_cofinite x)] with y hy
    intro h
    apply hy
    change (P.p - C (P.p.eval x)).eval y = 0
    rw [eval_sub,eval_C,h,sub_self]
  constructor
  · rintro (h|h)
    · left
      filter_upwards [hf, mem_nhdsWithin_of_mem_nhds h] with y he hy
      exact lt_of_le_of_ne hy he
    · right
      filter_upwards [hf, mem_nhdsWithin_of_mem_nhds h] with y he hy
      exact lt_of_le_of_ne hy he.symm
  · rintro (h|h)
    · left
      filter_upwards [eventually_nhdsWithin_iff.mp h] with y hy
      by_cases e : y = x
      · subst y; exact le_rfl
      exact (hy e).le
    · right
      filter_upwards [eventually_nhdsWithin_iff.mp h] with y hy
      by_cases e : y = x
      · subst y; exact le_rfl
      exact (hy e).le

theorem OddPosLeadPoly.mem_extrFinset_iff_strict (P : OddPosLeadPoly) (x : ℝ) :
    x ∈ P.extrFinset ↔ StrictTurningPoint P x :=
  P.mem_extrFinset.trans (isLocalExtr_iff_strictTurningPoint P x)

/-- The branch range defined by finite or infinite endpoints is exactly
the closure of the image of the open input branch. -/
theorem closure_openRange_eq (P : OddPosLeadPoly) (k : Fin (P.numExtr + 1)) :
    closure (openRange P k) = (P.closedRange k).toSet := by
  refine Set.Subset.antisymm (closure_minimal (openRange_subset_closedRange P k)
    (P.closedRange k).isClosed_toSet) ?_
  intro a ha
  obtain ⟨b,hb⟩ := (P.openInterval_nonempty k).image P.p.eval
  rw [Metric.mem_closure_iff]
  intro ε hε
  rcases lt_trichotomy a b with h|h|h
  · obtain ⟨z,haz,hz⟩ := exists_between (lt_min h (show a < a + ε by linarith))
    obtain ⟨hzb,hzε⟩ := lt_min_iff.mp hz
    refine ⟨z,mem_openRange_of_between_closedRange P k ha hb (Or.inl ⟨haz,hzb⟩),?_⟩
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr haz)]
    linarith
  · exact ⟨b,hb,by simpa [h] using hε⟩
  · obtain ⟨z,hz,hza⟩ := exists_between (max_lt h (show a - ε < a by linarith))
    obtain ⟨hbz,hzε⟩ := max_lt_iff.mp hz
    refine ⟨z,mem_openRange_of_between_closedRange P k ha hb (Or.inr ⟨hbz,hza⟩),?_⟩
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hza)]
    linarith

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- For any positive number of refinement steps, including the
dimension of any positive-order real symmetric or Hermitian target. -/
theorem glaeserIter_matPoly_eq_stableCore (P : OddPosLeadPoly) {d : ℕ} (hd : 1 ≤ d) :
    glaeserIter (matPoly (𝕜 := 𝕜) (n := n) P) d = stableCore (matPoly P) := by
  refine Set.Subset.antisymm ((glaeserIter_antitone _ hd).trans ?_)
    (stableCore_subset_glaeserIter _ _)
  rw [glaeserIter_one, stableCore_matPoly_eq_robustLocus, robustLocus_eq_openLocus_matPoly]

/-- The three loci, in the strict-extremum wording of the manuscript. -/
theorem matPoly_loci_strict (P : OddPosLeadPoly) :
    let f := matPoly (𝕜 := 𝕜) (n := n) P
    robustLocus f = stableCore f ∧ stableCore f = openLocus f ∧
    openLocus f = {A |
      (∀ i, ¬ StrictTurningPoint P (HermitianMat.sortedEig A i)) ∧
      (∀ i j, HermitianMat.sortedEig A i ≠ HermitianMat.sortedEig A j →
        P.p.eval (HermitianMat.sortedEig A i) ≠ P.p.eval (HermitianMat.sortedEig A j))} := by
  dsimp only
  rw [stableCore_matPoly_eq_robustLocus, robustLocus_eq_openLocus_matPoly, openLocus_matPoly_eq]
  simp only [IsSpectralOpen, isLocalExtr_iff_strictTurningPoint, and_self]

end StructureCompetition.MatrixPolynomial
