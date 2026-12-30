import KSFinalLieCenter

namespace KSFinal
noncomputable section
namespace Quartic

open KSFull KSFinal.Actual
variable {d : ℚ}


theorem complete_star (d : ℚ) (R : Submodule ℚ QMat) (hr : closed R)
    (hp : P d∈R) (hx : ∀ i, leftAxis d i ∈R ∧ rightAxis d i∈R)
    (i : Fin 8) (hi : i ≠ 2) : eV d i * eV d 2 ∈R := by
  rcases test_index i with rfl|rfl|⟨j,rfl⟩|⟨j,rfl⟩
  · exact hp
  · exact False.elim (hi rfl)
  · exact (hx j).1
  · have ht := hr _ (hx j).2 _ hp
    have h1 : eV d 1 * eV d 1 = 1 := by
      rw [eV_square,(sample_weights d 0).1,one_smul]
    obtain ⟨_,hh,_,hh',_⟩ := sample_orthogonal j
    rw [br,rightAxis,posA,P,posA,posB,V,
      TwoPairs.common_left _ _ _ h1 (eV_anti _ _ _ hh),
      TwoPairs.common_left _ _ _ h1 (eV_anti d 1 2 (by decide)),
      eV_anti d _ _ hh',neg_neg] at ht
    apply undo_scale R _ _ (by norm_num : (-2:ℚ)≠0)
    convert ht using 1
    module

theorem star_all (d : ℚ) (R : Submodule ℚ QMat) (hr : closed R)
    (h : ∀ i : Fin 8, i ≠ 2 → eV d i * eV d 2 ∈ R)
    (i j : Fin 8) (hne : i ≠ j) : eV d i * eV d j ∈ R := by
  by_cases hi : i=2
  · subst i
    rw [eV_anti d _ _ hne]
    exact R.neg_mem (h j hne.symm)
  by_cases hj : j=2
  · subst j
    exact h i hi
  have ht := hr _ (h i hi) _ (h j hj)
  have h1 : eV d 2 * eV d 2 = 1 := by
    rw [eV_square,(sample_weights d 0).2.1,one_smul]
  rw [br,TwoPairs.common_right _ _ _ h1 (eV_anti d _ _ (Ne.symm hj)),
    TwoPairs.common_right _ _ _ h1 (eV_anti d _ _ (Ne.symm hi)),
    eV_anti d _ _ hne.symm,neg_neg] at ht
  apply undo_scale R _ _ (by norm_num : (-2:ℚ)≠0)
  convert ht using 1
  module

/-- The four rational coefficients of just one complex structure
    generate every infinitesimal orthogonal rotation in the spin model. -/
theorem lie_generation (hd : 0<d) (p : Parameters d) (R : Submodule ℚ QMat)
    (hr : closed R) (hc : containsParts p R) :
    ∀ i j : Fin 8, i ≠ j → eV d i * eV d j ∈R :=
  star_all d R hr (complete_star d R hr (first_block hd p R hr hc) (axis_members hd p R hr hc))

end Quartic
end
end KSFinal
