import PencilGenericDegree
namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
attribute [local instance] Polynomial.algebra

def idFamily : Fin 31→PolySource := fun i=>C (MvPolynomial.X i)
lemma id_family_sub : familyPolySub idFamily=RingHom.id _ := by
  apply Polynomial.ringHom_ext
  · intro a
    rw [polySub_C]
    change familyCoeffSub idFamily a=C a
    have H : MvPolynomial.aeval idFamily =
        (Polynomial.CAlgHom (R:=ℚ) (A:=P31)).restrictScalars ℚ := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [idFamily]
    exact DFunLike.congr_fun H a
  · exact polySub_X _
lemma id_family_inj : Function.Injective (familyPolySub idFamily) := by
  rw [id_family_sub]
  exact Function.injective_id
lemma canon_forward_poly (p:PolySource) :
    fieldEmbedding idFamily id_family_inj
      (algebraMap PencilBase PencilField (algebraMap PolySource PencilBase p)) =
      algebraMap PolySource PencilSource p := by
  rw [fieldEmbedding_poly,baseEmbedding_poly]
  simp [polynomialEmbedding,id_family_sub]
def canonReverse : PencilSource→+*PencilField :=
  IsFractionRing.lift (g:= (algebraMap PencilBase PencilField).comp (algebraMap PolySource PencilBase))
    ((IsFractionRing.injective PencilBase PencilField).comp canonicalPoly_injective)
lemma canonReverse_poly (p:PolySource) :
    canonReverse (algebraMap PolySource PencilSource p)=
      algebraMap PencilBase PencilField (algebraMap PolySource PencilBase p) :=
  IsFractionRing.lift_algebraMap _ _
lemma canon_left : (canonReverse.comp (fieldEmbedding idFamily id_family_inj))=RingHom.id _ := by
  apply IsFractionRing.ringHom_ext (A:=PencilBase)
  intro a
  have H : (canonReverse.comp (baseEmbedding idFamily id_family_inj))=
      algebraMap PencilBase PencilField := by
    apply IsLocalization.ringHom_ext (M:=(nonZeroDivisors P31).map (C:P31→+*PolySource))
    apply RingHom.ext
    intro p
    change canonReverse (baseEmbedding idFamily id_family_inj (algebraMap PolySource PencilBase p))=_
    rw [baseEmbedding_poly]
    change canonReverse (algebraMap PolySource PencilSource (familyPolySub idFamily p))=_
    rw [id_family_sub]
    exact canonReverse_poly p
  change canonReverse (fieldEmbedding idFamily id_family_inj (algebraMap PencilBase PencilField a))=_
  rw [fieldEmbedding_poly]
  exact DFunLike.congr_fun H a
lemma canon_right : ((fieldEmbedding idFamily id_family_inj).comp canonReverse)=RingHom.id _ := by
  apply IsFractionRing.ringHom_ext (A:=PolySource)
  intro p
  rw [RingHom.comp_apply,canonReverse_poly,canon_forward_poly]
  rfl

def canon : PencilField≃+*PencilSource :=
  RingEquiv.ofRingHom (fieldEmbedding idFamily id_family_inj) canonReverse canon_right canon_left

def sourceIso : PencilSource≃+*L 32 :=
  IsFractionRing.ringEquivOfRingEquiv augEquiv.symm.toRingEquiv

lemma sourceIso_poly (p:PolySource) :
    sourceIso (algebraMap PolySource PencilSource p)=
      algebraMap (P 32) (L 32) (augEquiv.symm p) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _

def pencilTargetIso (f:Fin 31→PolySource) (hf:Function.Injective (familyPolySub f)) :
    PencilField≃+*K (augFamily f) :=
  canon.trans (sourceIso.trans (labels_independent (augFamily f)
    (aug_independent f hf)).aevalEquivField.toRingEquiv)

lemma targetIso_poly (f:Fin 31→PolySource) (hf:Function.Injective (familyPolySub f)) (p:PolySource) :
    algebraMap (K (augFamily f)) (L 32)
      (pencilTargetIso f hf (algebraMap PencilBase PencilField (algebraMap PolySource PencilBase p))) =
    algebraMap (P 32) (L 32) (augEquiv.symm (familyPolySub f p)) := by
  let h:=labels_independent (augFamily f) (aug_independent f hf)
  change (h.aevalEquivField (sourceIso (fieldEmbedding idFamily id_family_inj
    (algebraMap PencilBase PencilField (algebraMap PolySource PencilBase p)))):L 32)=_
  rw [canon_forward_poly,sourceIso_poly]
  rw [AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe]
  have H : MvPolynomial.aeval (labels (augFamily f)) =
      (IsScalarTower.toAlgHom ℚ (P 32) (L 32)).comp (augMap f) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [MvPolynomial.aeval_X,AlgHom.comp_apply]
    rfl
  rw [H,AlgHom.comp_apply]
  change algebraMap (P 32) (L 32) (augEquiv.symm (familyPolySub f
    (augEquiv (augEquiv.symm p))))=_
  rw [AlgEquiv.apply_symm_apply]
#print axioms targetIso_poly
end
end MultiplicationBudget.BReflection.Semilinear
