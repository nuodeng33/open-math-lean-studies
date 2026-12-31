import TriangleAxes

noncomputable section

namespace TriangleReturn

open Finset
open scoped RealInnerProductSpace

variable {E I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype I] [Fintype J]

open Module

variable [DecidableEq I]
omit [Fintype I] in
theorem relabel {c : I → ℝ} (z : I) :
    ∀ i j, diag c (Equiv.optionSubtypeNe z i) (Equiv.optionSubtypeNe z j) =
      diag (adjoin (c z) (fun i : {k // k ≠ z} => c i)) i j := by
  intro i j
  unfold diag
  simp only [(Equiv.optionSubtypeNe z).apply_eq_iff_eq]
  cases i <;> rfl

theorem chooseAxis (t : Tri E) {y : E} (b : OrthonormalBasis (Option I) ℝ E)
    (c : I → ℝ) (hb : b none=y)
    (he : ∀ i j, t y (b (some i)) (b (some j))=diag c i j) (z : I) :
    ∃ d : OrthonormalBasis (Option (Option {k // k ≠ z})) ℝ E,
        d none=y ∧ ∀ i j, t y (d (some i)) (d (some j)) =
               diag (adjoin (c z) (fun i : {k // k ≠ z} => c i)) i j := by
  let e := (Equiv.optionSubtypeNe z).optionCongr
  refine ⟨b.reindex e.symm,?_,?_⟩
  · rw [OrthonormalBasis.reindex_apply];exact hb
  · intro i j
    rw [OrthonormalBasis.reindex_apply,OrthonormalBasis.reindex_apply]
    exact (he _ _).trans (relabel z i j)

omit [DecidableEq I] in
theorem noEmpty [IsEmpty I] (t : Tri E) {y : E} (b : OrthonormalBasis (Option I) ℝ E)
    (hb : b none=y) (ht : t y y y = 1) :
    graph (coords t b) none = 1 := by
  have he : (default : Option I)=none := rfl
  simp [graph,gram,coords,hb,ht,he]

end TriangleReturn
