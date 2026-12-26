module

public import StructureCompetition.BinaryMode.Global
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! Singular frames with explicitly extended zero columns, without any simple-spectrum assumption. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
variable {d : ℕ}

theorem orthogonal_image_basis (T : E →L[ℝ] F) (hd : finrank ℝ E=d) :
    ∃ b : OrthonormalBasis (Fin d) ℝ E,
      ∀ i j, i≠j → ⟪T (b i),T (b j)⟫=0 := by
  let h := LinearMap.isSymmetric_adjoint_comp_self T.toLinearMap
  let b := h.eigenvectorBasis hd
  refine ⟨b,fun i j hij => ?_⟩
  change ⟪T.toLinearMap (b i),T.toLinearMap (b j)⟫=0
  rw [←LinearMap.adjoint_inner_right]
  change ⟪b i,(LinearMap.adjoint T.toLinearMap ∘ₗ T.toLinearMap) (b j)⟫=0
  rw [h.apply_eigenvectorBasis hd,real_inner_smul_right,b.orthonormal.2 hij,mul_zero]

theorem complete_columns (x : Fin d → F) (orth : ∀ i j, i≠j → ⟪x i,x j⟫=0)
    (hd : d ≤ finrank ℝ F) :
    ∃ w : Fin d → F, Orthonormal ℝ w ∧ ∀ i, x i=‖x i‖ • w i := by
  let ι := Fin d ⊕ Fin (finrank ℝ F - d)
  let z : ι → F := Sum.elim x (fun _ => 0)
  let v (i : ι) := ‖z i‖⁻¹ • z i
  let s : Set ι := {i | z i≠0}
  have card : finrank ℝ F = Fintype.card ι := by
    simp [ι,Nat.add_sub_of_le hd]
  have hz (i j : ι) (hij : i≠j) : ⟪z i,z j⟫=0 := by
    cases i <;> cases j <;> simp [z]
    exact orth _ _ (fun e => hij (congrArg Sum.inl e))
  have ho : Orthonormal ℝ (s.domRestrict v) := by
    refine ⟨fun i => normalized i.property,?_⟩
    intro i j hij
    change ⟪‖z i‖⁻¹ • z i,‖z j‖⁻¹ • z j⟫=0
    rw [real_inner_smul_left,real_inner_smul_right,hz i j (fun e => hij (Subtype.ext e)),
      mul_zero,mul_zero]
  obtain ⟨b,hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq card
  refine ⟨fun i => b (Sum.inl i),b.orthonormal.comp Sum.inl Sum.inl_injective,fun i => ?_⟩
  by_cases h : x i=0
  · simp [h]
  change x i = ‖x i‖ • b (Sum.inl i)
  rw [hb (Sum.inl i) h]
  change x i=‖x i‖ • ‖x i‖⁻¹ • x i
  exact (smul_inv_smul₀ (norm_ne_zero_iff.mpr h) (x i)).symm

theorem singular_frame (T : E →L[ℝ] F) (hd : finrank ℝ E=d) (h : d ≤ finrank ℝ F) :
    ∃ (b : OrthonormalBasis (Fin d) ℝ E) (w : Fin d → F),
      Orthonormal ℝ w ∧ ∀ i, T (b i)=‖T (b i)‖ • w i := by
  obtain ⟨b,hb⟩ := orthogonal_image_basis T hd
  exact ⟨b,complete_columns _ hb h⟩

end
end StructureCompetition.BinaryMode
