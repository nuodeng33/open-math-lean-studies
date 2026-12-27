import FiniteCenterResidue
namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
set_option linter.style.haveILetI false

def specialFamily (f:Fin 31→PolySource) : Fin 31→P31 := fun i=>(f i).eval 0
lemma specialFamily_independent (f:Fin 31→PolySource) (hs:Function.Injective (familySpecial f)) :
    AlgebraicIndependent ℚ (specialFamily f) :=
  algebraicIndependent_iff_injective_aeval.2 hs

def specialTargetIso (f:Fin 31→PolySource) (hs:Function.Injective (familySpecial f)) :
    L 31 ≃+* K (specialFamily f) :=
  (labels_independent (specialFamily f) (specialFamily_independent f hs)).aevalEquivField.toRingEquiv

lemma specialTargetIso_commutes (f:Fin 31→PolySource) (hs:Function.Injective (familySpecial f)) :
    (algebraMap (K (specialFamily f)) (L 31)).comp (specialTargetIso f hs).toRingHom=
      specialFieldEmbedding f hs := by
  apply IsFractionRing.ringHom_ext (A:=P31)
  intro p
  let h:=labels_independent (specialFamily f) (specialFamily_independent f hs)
  change (h.aevalEquivField (algebraMap P31 (L 31) p):L 31) =
    specialFieldEmbedding f hs (algebraMap P31 (L 31) p)
  rw [AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe,specialFieldEmbedding_poly]
  have H : MvPolynomial.aeval (labels (specialFamily f)) =
      (IsScalarTower.toAlgHom ℚ P31 (L 31)).comp (MvPolynomial.aeval (specialFamily f)) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [MvPolynomial.aeval_X,AlgHom.comp_apply,MvPolynomial.aeval_X]
    rfl
  rw [H,AlgHom.comp_apply]
  rfl

@[instance_reducible] def specialResidueAlg (f:Fin 31→PolySource) (hs:Function.Injective (familySpecial f)) :
    Algebra (L 31) (L 31) := (specialFieldEmbedding f hs).toAlgebra

theorem actualSpecialDegree (f:Fin 31→PolySource) (hs:Function.Injective (familySpecial f)) :
    @Module.finrank (L 31) (L 31) _ _ (specialResidueAlg f hs).toModule =
      Module.finrank (K (specialFamily f)) (L 31) := by
  refine @Algebra.finrank_eq_of_equiv_equiv (L 31) (L 31) _ _ (specialResidueAlg f hs)
    (K (specialFamily f)) (L 31) _ _ _ (specialTargetIso f hs) (RingEquiv.refl (L 31)) ?_
  change (algebraMap (K (specialFamily f)) (L 31)).comp (specialTargetIso f hs).toRingHom = specialFieldEmbedding f hs
  exact specialTargetIso_commutes f hs

lemma specialFamilyOne : specialFamily familyOne=actualG0Family := by
  funext i;exact first_special _ _
lemma specialFamilyTwo : specialFamily familyTwo=MF25.BQuarterTwist.actualHFamily := by
  funext i;exact second_special _ _
#print axioms actualSpecialDegree
end
end MultiplicationBudget.BReflection.Semilinear
