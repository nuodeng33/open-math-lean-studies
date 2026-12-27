import SignPoint481

/-! Computing the point map on an arbitrary smaller neighbourhood, including
a possible enlargement of its closed support. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open CategoryTheory Set TauCeti
noncomputable section

namespace SignComparison
variable {X : Type} [TopologicalSpace X]

abbrev hom25 {P Q : TopPair.{0}} (f : P ⟶ Q) := TopPair.singularHomologyMap f intOp 25

abbrev cut (U B : Set X) := TopPair.interPair (X := TopCat.of X) U B

def evalPair (U B : Set X) (f : X → SignModel) (hc : ContinuousOn f U)
    (hz : ∀ z ∈ U, z ∈ B → f z ≠ 0) : cut U B ⟶ signPair 0 :=
  TopPair.ofSubsetMap (X := TopCat.of U) (Y := TopCat.of SignModel)
    (TopCat.ofHom ⟨fun z : U => f z, continuousOn_iff_continuous_domRestrict.mp hc⟩)
    (fun z hz' => hz z z.property hz')

set_option maxHeartbeats 600000 in
theorem eval_homotopy {U B : Set X} {f g : X → SignModel}
    {hf : ContinuousOn f U} {hg : ContinuousOn g U}
    {h₀ : ∀ z ∈ U, z ∈ B → f z ≠ 0} {h₁ : ∀ z ∈ U, z ∈ B → g z ≠ 0}
    (F : unitInterval × U → SignModel) (hc : Continuous F)
    (hz : ∀ t (z : U), (z : X) ∈ B → F (t,z) ≠ 0)
    (a : ∀ z : U, F (0,z) = f z) (b : ∀ z : U, F (1,z) = g z) :
    hom25 (evalPair U B f hf h₀) = hom25 (evalPair U B g hg h₁) := by
  let p : TopCat.of U ⟶ TopCat.of SignModel :=
    TopCat.ofHom ⟨fun z : U => f z, continuousOn_iff_continuous_domRestrict.mp hf⟩
  let q : TopCat.of U ⟶ TopCat.of SignModel :=
    TopCat.ofHom ⟨fun z : U => g z, continuousOn_iff_continuous_domRestrict.mp hg⟩
  let H : p.hom.Homotopy q.hom := ⟨⟨F,hc⟩,a,b⟩
  exact (TopPair.ofSubsetHomotopy (X := TopCat.of U) (Y := TopCat.of SignModel)
    (B := (Subtype.val ⁻¹' B : Set U)) (B' := {(0 : SignModel)}ᶜ)
    (g₀ := p) (g₁ := q) H (fun t z hz' => hz t z hz')).congr_singularHomologyMap intOp 25


def centeredPair {U B : Set X} (φ : OpenPartialHomeomorph X SignModel)
    (x : X) (hx : x ∈ φ.source) (hu : U ⊆ φ.source) (hb : x ∉ B) :
    cut U B ⟶ signPair 0 :=
  evalPair U B (fun z => φ z - φ x) ((φ.continuousOn.mono hu).sub continuousOn_const)
    (fun _ hz hz' h => hb (φ.injOn (hu hz) hx (sub_eq_zero.mp h) ▸ hz'))

def cutToPoint {U B : Set X} (x : X) (hb : x ∉ B) :
    cut U B ⟶ TopPair.ofSubset (X := TopCat.of X) {x}ᶜ :=
  TopPair.interPairMapOfSubset (X := TopCat.of X)
    (fun y hy he => hb ((show y = x from he) ▸ hy.2))

variable [T2Space X]

theorem restrict_center {U B : Set X} (φ : OpenPartialHomeomorph X SignModel)
    (x : X) (hx : x ∈ φ.source) (hu : U ⊆ φ.source) (hb : x ∉ B) :
    hom25 (cutToPoint (U := U) x hb) ≫ (centeredChart φ x hx).hom =
      hom25 (centeredPair φ x hx hu hb) := by
  let i : cut U B ⟶ cut φ.source {x}ᶜ :=
    TopPair.ofSubsetMap (X := TopCat.of U) (Y := TopCat.of φ.source)
      (TopCat.ofHom (ContinuousMap.inclusion hu)) (fun z hz he =>
        hb ((show (z : X) = x from he) ▸ hz))
  have hi : cutToPoint (U := U) x hb =
      i ≫ TopPair.excisionMap (X := TopCat.of X) φ.source {x}ᶜ := by
    apply TopPair.hom_ext_of_fst
    rfl
  unfold hom25 centeredChart
  rw [hi, TopPair.singularHomologyMap_comp, Iso.trans_hom, asIso_hom, Category.assoc,
    singularHomologyMap_excisionMap_comp_singularHomologyComplSingletonIsoOfChart_hom_assoc,
    ← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_comp,
    ← TopPair.singularHomologyMap_comp]
  congr 1

end SignComparison
end
end MultiplicationBudget.DropUnion.Twisted481
