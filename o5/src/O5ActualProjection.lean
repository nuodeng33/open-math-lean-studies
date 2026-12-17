module

public import O5Projection
public import O5Conjugate

@[expose] public section

/-! The manuscript's actual conjugate-character span and exactly its uniform
L² orthogonal-projection norm; neither the probes nor their pairing, unit
norm, and lack of double counting are assumed. -/
open scoped InnerProductSpace
open Finset Set MAIS.SelectionNonzeroLimit MAIS.SelectionRadial
namespace MAIS.O5Regular
noncomputable section
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

omit [Group G] [DecidableEq G] in
theorem paired_star (χ : G → ℂ) : paired G (star χ) = paired G χ := by
  classical
  simp only [paired,star_star,Finset.pair_comm]

omit [Group G] [DecidableEq G] in
theorem paired_eq_iff_mem (χ ψ : G → ℂ) :
    paired G χ = paired G ψ ↔ ψ ∈ paired G χ := by
  classical
  constructor
  · intro h
    rw [h]
    simp [paired]
  · intro h
    simp only [paired,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · rfl
    · exact (paired_star χ).symm

theorem tensor_is_orthonormal :
    Orthonormal ℂ (tensor ∘ (Subtype.val : Species G → G → ℂ)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  obtain ⟨V,hV,hVχ⟩ := ((chars_iff G i.val).mp i.2).1
  obtain ⟨W,hW,hWψ⟩ := ((chars_iff G j.val).mp j.2).1
  change ⟪tensor i.val, tensor j.val⟫_ℂ = _
  rw [tensor_inner, ← hVχ, ← hWψ]
  simp_rw [← character_inv_eq_star, mul_comm (V.character _)]
  change charPair W.character V.character = _
  rw [charpair_characters W V, hWψ, hVχ]
  simp only [Subtype.val_inj,eq_comm]

theorem true_class_image (k : Key G) :
    (positions (labelOf G) k).image (tensor ∘ (Subtype.val : Species G → G → ℂ)) =
      k.val.image tensor := by
  classical
  have hk : k.val ∈ labels G := k.2
  obtain ⟨χ,hχ, hEq⟩ := Finset.mem_image.mp hk
  ext w
  simp only [Finset.mem_image,positions,Finset.mem_filter,Finset.mem_univ,
    true_and,Function.comp_apply]
  constructor
  · rintro ⟨i,hi,rfl⟩
    refine ⟨i.val, ?_, rfl⟩
    rw [← congrArg Subtype.val hi]
    change i.val ∈ paired G i.val
    simp [paired]
  · rintro ⟨ψ,hψ,rfl⟩
    rw [← hEq] at hψ
    have hψ' : ψ ∈ chars G := by
      simp only [paired,Finset.mem_insert,Finset.mem_singleton] at hψ
      rcases hψ with rfl | rfl
      · exact hχ
      · exact conjugate_mem hχ
    refine ⟨⟨ψ,hψ'⟩,Subtype.ext ?_,rfl⟩
    change paired G ψ = k.val
    rw [← hEq]
    exact ((paired_eq_iff_mem χ ψ).mpr hψ).symm

theorem actual_classSpan (k : Key G) :
    classSpan (Subtype.val : Species G → G → ℂ) (labelOf G) k =
      Submodule.span ℂ (k.val.image tensor : Set (TableSpace G)) := by
  simp only [classSpan,true_class_image]

theorem paper_projection (v : LogitTable G) (k : Key G) :
    spectralWeight (labelOf G) (Subtype.val : Species G → G → ℂ) v k =
      ‖(Submodule.span ℂ (k.val.image tensor : Set (TableSpace G))).orthogonalProjection
        (table (asComplex (MAIS.SelectionNonzeroLimit.normalize v)))‖ := by
  refine (projection_identity Subtype.val (labelOf G) tensor_is_orthonormal v k).symm.trans ?_
  exact congrArg (fun S : Submodule ℂ (TableSpace G) => ‖S.orthogonalProjection
    (table (asComplex (MAIS.SelectionNonzeroLimit.normalize v)))‖) (actual_classSpan k)

variable {I : Type} [Fintype I]
theorem weight_is_paper_projection (p : Params I G) (k : Key G) :
    weight G p k =
      ‖(Submodule.span ℂ (k.val.image tensor : Set (TableSpace G))).orthogonalProjection
        (table (asComplex (MAIS.SelectionNonzeroLimit.normalize (centeredLogits p))))‖ :=
  paper_projection (centeredLogits p) k

end
end MAIS.O5Regular
#print axioms MAIS.O5Regular.tensor_is_orthonormal
#print axioms MAIS.O5Regular.weight_is_paper_projection
