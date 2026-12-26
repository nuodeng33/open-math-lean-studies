module

public import TensorFrontiers.TR19.Small.Table
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-! A radical vector forces an isotropic subspace of more than half dimension. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition.BinaryMode TensorFrontiers.TR19.Pencil Module
open scoped RealInnerProductSpace Matrix Classical

namespace TensorFrontiers.TR19.Small


open LinearMap (BilinForm)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem enlarge {B : BilinForm ℝ E} (h : B.IsAlt) {W : Submodule ℝ E}
    (hw : W ≤ B.orthogonal W) {x : E} (hx : x ∈ B.orthogonal W) :
    W ⊔ ℝ ∙ x ≤ B.orthogonal (W ⊔ ℝ ∙ x) := by
  rintro u hu v hv
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hu
  obtain ⟨c,hc,d,hd,rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hb
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hd
  have hz : B x a = 0 := h.isRefl _ _ (hx _ ha)
  simp [map_add,map_smul,h.self_eq_zero,hz,hw ha c hc,hx c hc]

theorem radical_subspace {B : BilinForm ℝ E} (h : B.IsAlt)
    {v : E} (hv : v ≠ 0) (hb : ∀ y, B v y = 0) :
    ∃ W : Submodule ℝ E, finrank ℝ E < 2 * finrank ℝ W ∧
      ∀ x ∈ W, ∀ y ∈ W, B x y = 0 := by
  have hker : B.ker ≤ B.orthogonal B.ker := by
    intro x _ y hy
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp hy) x
  obtain ⟨W,hW,hmax⟩ := exists_maximal_ge_of_wellFoundedGT
    (fun X : Submodule ℝ E => X ≤ B.orthogonal X) B.ker hker
  have he : B.orthogonal W = W := by
    apply le_antisymm _ hmax.1
    intro x hx
    apply hmax.2 (enlarge h hmax.1 hx) le_sup_left
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
  have hp : 0 < finrank ℝ B.ker := by
    have hmem : v ∈ B.ker := LinearMap.mem_ker.mpr (LinearMap.ext hb)
    exact Module.finrank_pos_iff.mpr ⟨⟨⟨v,hmem⟩, 0,
      fun he => hv (congrArg Subtype.val he)⟩⟩
  have hd := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := B) W
  rw [he,inf_eq_right.mpr hW] at hd
  exact ⟨W,by omega,fun _ hx _ hy => hmax.1 hy _ hx⟩

end TensorFrontiers.TR19.Small
