import Cohom481

/-! Generators at chart points, obtained by translation to the same model origin. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open CategoryTheory Set TauCeti
noncomputable section

abbrev SignModel := Fin 25 → ℝ

abbrev signPair (x : SignModel) :=
  TopPair.ofSubset (X := TopCat.of SignModel) {x}ᶜ

def shiftPair (a : SignModel) : signPair a ≅ signPair 0 :=
  TopPair.ofSubsetIso (X := TopCat.of SignModel) (Y := TopCat.of SignModel)
    (Homeomorph.subRight a) (fun z => by
      change z ≠ a ↔ z - a ≠ 0
      exact sub_ne_zero.symm)

def signOrigin : (signPair 0).singularHomology intOp 25 ≅ intOp :=
  singularHomologyComplSingletonIsoOfFinrankEq intOp (OpenPartialHomeomorph.refl SignModel)
    (x := 0) (by exact mem_univ _) (n := 24) (by simp [SignModel])

variable {X : Type} [TopologicalSpace X] [T2Space X]

def centeredChart (φ : OpenPartialHomeomorph X SignModel) (x : X) (hx : x ∈ φ.source) :
    (TopPair.ofSubset (X := TopCat.of X) {x}ᶜ).singularHomology intOp 25 ≅
      (signPair 0).singularHomology intOp 25 :=
  singularHomologyComplSingletonIsoOfChart intOp φ hx 25 ≪≫
    asIso (TopPair.singularHomologyMap (shiftPair (φ x)).hom intOp 25)

def signedPoint (φ : OpenPartialHomeomorph X SignModel) (x : X) (hx : x ∈ φ.source) :
    relInt (X := X) {x}ᶜ 25 :=
  (centeredChart φ x hx ≪≫ signOrigin).hom.unop (1 : ℤ)

private theorem generator_of_iso {M : ModuleCat.{0} ℤ} (e : M ≅ ModuleCat.of ℤ ℤ)
    (a : M) : ∃ m : ℤ, m • e.inv (1 : ℤ) = a := by
  refine ⟨e.hom a, ?_⟩
  rw [← map_zsmul, zsmul_eq_mul, mul_one]
  exact ConcreteCategory.congr_hom e.hom_inv_id a

theorem signedPoint_generates (φ : OpenPartialHomeomorph X SignModel) (x : X)
    (hx : x ∈ φ.source) (a : relInt (X := X) {x}ᶜ 25) :
    ∃ m : ℤ, m • signedPoint φ x hx = a := by
  exact generator_of_iso (centeredChart φ x hx ≪≫ signOrigin).unop.symm a

#print axioms signedPoint
#print axioms signedPoint_generates
end
end MultiplicationBudget.DropUnion.Twisted481
