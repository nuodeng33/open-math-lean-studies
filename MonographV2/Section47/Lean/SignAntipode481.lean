import SignRestrict481

/-! The antipodal automorphism on the relative group of the model origin. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open CategoryTheory Set TauCeti
noncomputable section

namespace SignComparison
open Metric

def antipode (V : Type) [NormedAddCommGroup V] :
    TopPair.ofSubset (X := TopCat.of V) {(0 : V)}ᶜ ⟶
    TopPair.ofSubset (X := TopCat.of V) {(0 : V)}ᶜ :=
  TopPair.ofSubsetMap (X := TopCat.of V) (Y := TopCat.of V)
    (TopCat.ofHom ⟨Neg.neg, continuous_neg⟩)
    (fun _ h e => h (neg_eq_zero.mp e))

abbrev Round := EuclideanSpace ℝ (Fin 25)
abbrev roundOrigin := TopPair.ofSubset (X := TopCat.of Round) {(0 : Round)}ᶜ
abbrev roundSphere := TopCat.of (sphere (0 : Round) 1)

def sphereNeg : roundSphere ⟶ roundSphere :=
  TopCat.ofHom ⟨Neg.neg, continuous_neg⟩

def radial : roundOrigin.snd ⟶ roundSphere :=
  TopCat.ofHom (complSingletonHomotopyEquivSphere (0 : Round)).toFun

theorem radial_neg :
    TopPair.Hom.snd (antipode Round) ≫ radial = radial ≫ sphereNeg := by
  apply TopCat.ext
  intro z
  apply Subtype.ext
  let y : ({(0 : Round)}ᶜ : Set Round) := ⟨-z.val, neg_ne_zero.mpr z.property⟩
  change (complSingletonHomotopyEquivSphere (0 : Round) y : Round) =
    -(complSingletonHomotopyEquivSphere (0 : Round) z : Round)
  rw [coe_complSingletonHomotopyEquivSphere_apply, coe_complSingletonHomotopyEquivSphere_apply]
  simp only [y, sub_zero, norm_neg, smul_neg]

theorem round_neg : hom25 (antipode Round) = -𝟙 _ := by
  let F := reducedSingularHomologyFunctor intOp 24
  have he : F.map sphereNeg = -𝟙 _ := by
    have h := reducedSingularHomologyFunctor_map_sphere_neg intOp (n := 24)
      (E := Round) (by simp [Round])
    rw [show (-1 : ℤ) ^ (24 + 1) = -1 by decide, neg_one_zsmul] at h
    exact h
  have hi : IsIso (F.map radial) := by
    let e := (complSingletonHomotopyEquivSphere (0 : Round)).reducedSingularHomologyIso intOp 24
    exact e.isIso_hom
  have ht : ContractibleSpace roundOrigin.fst := inferInstanceAs (ContractibleSpace Round)
  apply (cancel_mono (roundOrigin.reducedSingularHomologyδ intOp 24)).1
  apply (cancel_mono (F.map radial)).1
  unfold hom25
  rw [← TopPair.reducedSingularHomologyδ_naturality, Category.assoc,
    ← Functor.map_comp, radial_neg, Functor.map_comp, he, Preadditive.comp_neg,
    Preadditive.comp_neg, Preadditive.neg_comp, Preadditive.neg_comp,
    Category.comp_id, Category.id_comp]

theorem model_neg : hom25 (antipode SignModel) = -𝟙 _ := by
  let g := (EuclideanSpace.equiv (Fin 25) ℝ).symm
  let e : signPair 0 ≅ roundOrigin :=
    TopPair.ofSubsetIso (X := TopCat.of SignModel) (Y := TopCat.of Round)
      g.toHomeomorph (fun z => by
        change z ≠ 0 ↔ g z ≠ 0
        exact g.map_ne_zero_iff.symm)
  have h : antipode SignModel ≫ e.hom = e.hom ≫ antipode Round := by
    apply TopPair.hom_ext_of_fst
    apply TopCat.ext
    intro z
    exact map_neg g (show SignModel from z)
  apply (cancel_mono (TopPair.singularHomologyMap e.hom intOp 25)).1
  have ha := round_neg
  unfold hom25 at ha ⊢
  rw [← TopPair.singularHomologyMap_comp, h, TopPair.singularHomologyMap_comp, ha,
    Preadditive.comp_neg, Preadditive.neg_comp, Category.comp_id, Category.id_comp]

#print axioms model_neg
end SignComparison
end
end MultiplicationBudget.DropUnion.Twisted481
