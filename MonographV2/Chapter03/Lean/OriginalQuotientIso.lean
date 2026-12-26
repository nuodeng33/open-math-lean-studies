import OriginalPointMaps
open Polynomial
namespace MultiplicationBudget.BCoordAlgebra
open BRowBridge OrderedB BRawRing PresentedPoints
noncomputable section
variable {A : Type} [CommRing A] [Nontrivial A] [Algebra ℚ A]
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

theorem presented_nontrivial_iff (q:A[X]) (hq:Centered q 32) :
    Nontrivial (AffineAlgebra q) ↔ Nontrivial (ElevenAlgebra q) := by
  constructor
  · intro h
    let _:=h
    exact PresentedPoints.nontrivial_of_point (originalPointEquiv q hq (universal (affineEquations q)))
  · intro h
    let _:=h
    exact PresentedPoints.nontrivial_of_point ((originalPointEquiv q hq).symm (universal (rowEquations q)))

section Nonzero
variable (q:A[X]) (hq:Centered q 32)
variable [Nontrivial (AffineAlgebra q)] [Nontrivial (ElevenAlgebra q)]

def toElevenRing : AffineAlgebra q→ₐ[A] ElevenAlgebra q :=
  evaluate _ ((originalPointEquiv q hq).symm (universal (rowEquations q)))
def toAffineRing : ElevenAlgebra q→ₐ[A] AffineAlgebra q :=
  evaluate _ (originalPointEquiv q hq (universal (affineEquations q)))

omit [Nontrivial (AffineAlgebra q)] in
lemma eval_toEleven :
    mapPoint (toElevenRing q hq) (affineEquations q) (universal (affineEquations q)) =
      (originalPointEquiv q hq).symm (universal (rowEquations q)) :=
  (pointEquiv _).apply_symm_apply _
omit [Nontrivial (ElevenAlgebra q)] in
lemma eval_toAffine :
    mapPoint (toAffineRing q hq) (rowEquations q) (universal (rowEquations q)) =
      originalPointEquiv q hq (universal (affineEquations q)) :=
  (pointEquiv _).apply_symm_apply _

lemma comp_toEleven :
    (toElevenRing q hq).comp (toAffineRing q hq)=AlgHom.id A (ElevenAlgebra q) := by
  apply PresentedPoints.hom_ext
  intro i
  have h:=toRows_natural (toElevenRing q hq) q hq (universal (affineEquations q))
  rw [eval_toEleven,Equiv.apply_symm_apply,←eval_toAffine] at h
  have he:=congrArg (fun w:Point (rowEquations q) (ElevenAlgebra q)=>w.val i) h
  exact he
lemma comp_toAffine :
    (toAffineRing q hq).comp (toElevenRing q hq)=AlgHom.id A (AffineAlgebra q) := by
  apply PresentedPoints.hom_ext
  intro i
  have h:=toAffine_natural (toAffineRing q hq) q hq (universal (rowEquations q))
  rw [eval_toAffine,Equiv.symm_apply_apply,←eval_toEleven] at h
  have he:=congrArg (fun w:Point (affineEquations q) (AffineAlgebra q)=>w.val i) h
  exact he
end Nonzero

/-- Actual original unlocalized coordinate quotient isomorphism over any
nontrivial commutative rational base algebra and any centered monic target.
Empty scheme (zero coordinate ring) included, with no finiteness assumption. -/
def originalQuotientIso (q:A[X]) (hq:Centered q 32) : AffineAlgebra q ≃ₐ[A] ElevenAlgebra q := by
  by_cases h:Nontrivial (AffineAlgebra q)
  · letI:=h
    letI:Nontrivial (ElevenAlgebra q):=(presented_nontrivial_iff q hq).mp h
    exact AlgEquiv.ofAlgHom (toElevenRing q hq) (toAffineRing q hq) (comp_toEleven q hq) (comp_toAffine q hq)
  · letI:Subsingleton (AffineAlgebra q):=not_nontrivial_iff_subsingleton.mp h
    have h' : ¬ Nontrivial (ElevenAlgebra q) := fun hn=> h ((presented_nontrivial_iff q hq).mpr hn)
    letI:Subsingleton (ElevenAlgebra q):=not_nontrivial_iff_subsingleton.mp h'
    exact default

/-- Actual algebraic multiplicity (module length) is preserved; finite length
is not postulated. Applies also to all base changes with nilpotents. -/
theorem original_length_eq (q:A[X]) (hq:Centered q 32) :
    Module.length A (AffineAlgebra q)=Module.length A (ElevenAlgebra q) :=
  (originalQuotientIso q hq).toLinearEquiv.length_eq

#print axioms originalQuotientIso
#print axioms original_length_eq
end
end MultiplicationBudget.BCoordAlgebra
