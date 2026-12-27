import SignPath481
import SignAntipode481

/-! The sign of a linear change of variables, acting on relative chains in
the opposite category. Odd ambient dimension reduces the negative case to
the antipodal action. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open CategoryTheory Set TauCeti
noncomputable section

namespace SignComparison

def linearPair (A : SignModel →L[ℝ] SignModel)
    (hz : ∀ z, z ≠ 0 → A z ≠ 0) : signPair 0 ⟶ signPair 0 :=
  TopPair.ofSubsetMap (X := TopCat.of SignModel) (Y := TopCat.of SignModel)
    (TopCat.ofHom ⟨A, A.continuous⟩) hz

theorem linear_pos (A : SignModel →L[ℝ] SignModel)
    (hz : ∀ z, z ≠ 0 → A z ≠ 0) (hd : 0 < A.toLinearMap.det) :
    hom25 (linearPair A hz) = 𝟙 _ := by
  obtain ⟨H,hc,h₀,h₁,hn⟩ := linear_path A.toLinearMap hd
  let f : TopCat.of SignModel ⟶ TopCat.of SignModel := TopCat.ofHom ⟨A,A.continuous⟩
  let F : (TopCat.Hom.hom (𝟙 (TopCat.of SignModel))).Homotopy f.hom :=
    ⟨⟨H,hc⟩,h₀,h₁⟩
  have hh := (TopPair.ofSubsetHomotopy (X := TopCat.of SignModel) (Y := TopCat.of SignModel)
    (B := {(0 : SignModel)}ᶜ) (B' := {(0 : SignModel)}ᶜ)
    (g₀ := 𝟙 _) (g₁ := f) F hn).congr_singularHomologyMap intOp 25
  erw [TopPair.ofSubsetMap_id (X := TopCat.of SignModel) (B := {(0 : SignModel)}ᶜ),
    TopPair.singularHomologyMap_id] at hh
  exact hh.symm

variable (A : SignModel ≃L[ℝ] SignModel)

def derivativePair : signPair 0 ⟶ signPair 0 :=
  linearPair A.toContinuousLinearMap (fun _ hz => A.map_ne_zero_iff.mpr hz)

theorem derivative_sign :
    hom25 (derivativePair A) =
      if 0 < LinearMap.det A.toLinearEquiv.toLinearMap then 𝟙 _ else -𝟙 _ := by
  split
  · next he => exact linear_pos _ _ he
  next hn =>
    let L := A.toContinuousLinearMap
    have hL : L.toLinearMap.det < 0 :=
      lt_of_le_of_ne (le_of_not_gt hn) A.toLinearEquiv.isUnit_det'.ne_zero
    have hp : 0 < (-L).toLinearMap.det := by
      change 0 < LinearMap.det (-L.toLinearMap)
      rw [← neg_one_smul ℝ, LinearMap.det_smul]
      rw [show Module.finrank ℝ SignModel = 25 by simp [SignModel],
        show (-1 : ℝ) ^ 25 = -1 by norm_num, neg_one_mul]
      exact neg_pos.mpr hL
    have hz (z : SignModel) (h : z ≠ 0) : (-L) z ≠ 0 :=
      neg_ne_zero.mpr (A.map_ne_zero_iff.mpr h)
    have he : derivativePair A = linearPair (-L) hz ≫ antipode SignModel := by
      apply TopPair.hom_ext_of_fst
      apply TopCat.ext
      intro z
      exact (neg_neg (A z)).symm
    have hi := linear_pos (-L) hz hp
    have ha := model_neg
    unfold hom25 at hi ha ⊢
    rw [he, TopPair.singularHomologyMap_comp, hi, Category.id_comp, ha]

#print axioms derivative_sign
end SignComparison
end
end MultiplicationBudget.DropUnion.Twisted481
