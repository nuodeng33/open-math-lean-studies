import AffinePrefixProgram
namespace StructureCompetition.PrefixFamilies
open Polynomial PencilSelection Submodule
open scoped Polynomial
noncomputable section
theorem linearAffine_left_inverse (a b : ℝ) (ha : a≠0) (p : ℝ[X]) :
    linearAffine a⁻¹ (-b/a) (linearAffine a b p)=p := by
  have e := linearAffine_inverse a⁻¹ (-b/a) (inv_ne_zero ha) p
  rw [inv_inv] at e
  have h : -(-b/a)/a⁻¹=b := by field_simp
  rwa [h] at e
theorem affine_space_map_inverse (θ : Parameters) (a q : ℝ) (ha : a≠0) :
    (space θ).map (linearAffine a⁻¹ (-(q+a*θ.u/4)/a)) = space (transformed θ a q) := by
  let b := q+a*θ.u/4
  change (space θ).map (linearAffine a⁻¹ (-b/a)) = _
  rw [← affine_space_map θ a q ha]
  change ((space (transformed θ a q)).map (linearAffine a b)).map (linearAffine a⁻¹ (-b/a)) = _
  ext p
  constructor
  · rintro ⟨f,⟨g,hg,rfl⟩,rfl⟩
    rw [linearAffine_left_inverse a b ha]
    exact hg
  · intro h
    exact ⟨linearAffine a b p,⟨p,h,rfl⟩,linearAffine_left_inverse a b ha p⟩
theorem runs_transformed_iff {θ : Parameters} {j : ℕ} {Y : ℝ[X]}
    {a q : ℝ} (ha : a≠0) :
    runs (transformed θ a q) j Y ↔ runs θ j (linearAffine a (q+a*θ.u/4) Y) := by
  constructor
  · exact runs_transformed_forward ha
  rintro ⟨V,p,hY⟩
  let b := q+a*θ.u/4
  have hp := map_program_affine p a⁻¹ (-b/a)
  rw [affine_space_map_inverse θ a q ha] at hp
  refine ⟨_,hp,?_⟩
  rw [←linearAffine_left_inverse a b ha Y]
  exact ⟨_,hY,rfl⟩
#print axioms runs_transformed_iff
end
end StructureCompetition.PrefixFamilies
