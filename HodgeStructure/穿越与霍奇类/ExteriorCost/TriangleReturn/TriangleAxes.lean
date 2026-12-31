import TriangleSlice

noncomputable section

namespace TriangleReturn

open Finset
open scoped RealInnerProductSpace

variable {E I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype I] [Fintype J]

open Module

variable [FiniteDimensional ℝ E]

theorem axisCount {y : E} (hy : ‖y‖=1) :
    finrank ℝ E = 1+finrank ℝ (Perp y) := by
  have hn : y ≠ 0 := by intro h;rw [h,norm_zero] at hy; exact zero_ne_one hy
  have he := (ℝ ∙ y).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hn] at he
  exact he.symm

theorem extendAxes {y : E} (hy : ‖y‖=1) (b : OrthonormalBasis I ℝ (Perp y)) :
    ∃ c : OrthonormalBasis (Option I) ℝ E, c none=y ∧ ∀ i, c (some i)=(b i).val := by
  classical
  let f : Option I → E := fun k => Option.elim k y (fun i => (b i).val)
  have ho : Orthonormal ℝ f := by
    apply orthonormal_iff_ite.mpr
    intro i j
    cases i <;> cases j
    · simp [f, hy]
    · rename_i j
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b j).property
    · rename_i i
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b i).property
    · rename_i i j
      change ⟪(b i).val,(b j).val⟫ = _
      rw [← Submodule.coe_inner, b.inner_eq_ite]
      simp
  have hs : Fintype.card (Option I) = finrank ℝ E := by
    rw [Fintype.card_option,axisCount hy,finrank_eq_card_basis b.toBasis,add_comm]
  have he := (basisOfOrthonormalOfCardEqFinrank ho hs).span_eq
  rw [coe_basisOfOrthonormalOfCardEqFinrank] at he
  refine ⟨OrthonormalBasis.mk ho he.ge,?_,?_⟩
  · rw [OrthonormalBasis.coe_mk]; rfl
  · intro i; rw [OrthonormalBasis.coe_mk]; rfl

theorem sliceBasis (t : Tri E) (ht : Symmetric t) {y : E} (hy : ‖y‖=1) :
    ∃ (b : OrthonormalBasis (Option (Fin (finrank ℝ (Perp y)))) ℝ E)
      (c : Fin (finrank ℝ (Perp y)) → ℝ), b none = y ∧
       ∀ i j, t y (b (some i)) (b (some j)) = diag c i j := by
  obtain ⟨d,c,hd⟩ := eigens t ht y
  obtain ⟨b,hb,hh⟩ := extendAxes hy d
  refine ⟨b,c,hb,?_⟩
  intro i j
  rw [hh i,hh j,hd]

end TriangleReturn
