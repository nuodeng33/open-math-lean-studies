import PencilFieldIso
namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option linter.style.haveILetI false
attribute [local instance] Polynomial.algebra

theorem pencil_commutation (f:Fin 31→PolySource) (hf:Function.Injective (familyPolySub f)) :
  (algebraMap (K (augFamily f)) (L 32)).comp (pencilTargetIso f hf).toRingHom =
    sourceIso.toRingHom.comp (fieldEmbedding f hf) := by
  apply IsFractionRing.ringHom_ext (A:=PencilBase)
  intro a
  have H :
      ((algebraMap (K (augFamily f)) (L 32)).comp (pencilTargetIso f hf).toRingHom).comp
        (algebraMap PencilBase PencilField) = sourceIso.toRingHom.comp (baseEmbedding f hf) := by
    apply IsLocalization.ringHom_ext (M:=(nonZeroDivisors P31).map (C:P31→+*PolySource))
    apply RingHom.ext
    intro p
    change algebraMap (K (augFamily f)) (L 32)
      (pencilTargetIso f hf (algebraMap PencilBase PencilField (algebraMap PolySource PencilBase p))) =
      sourceIso (baseEmbedding f hf (algebraMap PolySource PencilBase p))
    rw [targetIso_poly,baseEmbedding_poly]
    exact (sourceIso_poly (familyPolySub f p)).symm
  exact (DFunLike.congr_fun H a).trans (by rw [RingHom.comp_apply,RingHom.comp_apply,fieldEmbedding_poly])

@[instance_reducible] def pencilAlgebra (f:Fin 31→PolySource) (hf:Function.Injective (familyPolySub f)) :
    Algebra PencilField PencilSource := (fieldEmbedding f hf).toAlgebra

@[instance_reducible] def pencilBaseAlgebra (f:Fin 31→PolySource) (hf:Function.Injective (familyPolySub f)) :
    Algebra PencilBase PencilSource := (baseEmbedding f hf).toAlgebra

lemma pencilTower (f:Fin 31→PolySource) (hf:Function.Injective (familyPolySub f)) :
    letI := pencilAlgebra f hf
    letI := pencilBaseAlgebra f hf
    IsScalarTower PencilBase PencilField PencilSource := by
  letI := pencilAlgebra f hf
  letI := pencilBaseAlgebra f hf
  exact IsScalarTower.of_algebraMap_eq fun a=>(fieldEmbedding_poly f hf a).symm

theorem actualPencilDegree (f:Fin 31→PolySource) (hf:Function.Injective (familyPolySub f)) :
    letI := pencilAlgebra f hf
    Module.finrank PencilField PencilSource=Module.finrank (K (augFamily f)) (L 32) := by
  letI := pencilAlgebra f hf
  exact Algebra.finrank_eq_of_equiv_equiv (pencilTargetIso f hf) sourceIso (pencil_commutation f hf)

theorem actualPencilFinite (f:Fin 31→PolySource) (hf:Function.Injective (familyPolySub f)) :
    letI := pencilAlgebra f hf
    Module.Finite PencilField PencilSource := by
  letI := pencilAlgebra f hf
  let := target_finite (augFamily f) (aug_independent f hf)
  have h:0<Module.finrank (K (augFamily f)) (L 32) := Module.finrank_pos
  rw [←actualPencilDegree f hf] at h
  by_contra hh
  rw [Module.finrank_of_not_finite hh] at h
  omega

theorem actualFirstDegree :
    letI := pencilAlgebra familyOne familyOne_injective
    Module.finrank PencilField PencilSource=OrderedB.N :=
  (actualPencilDegree _ _).trans augmented_first_degree

theorem actualSecondDegree :
    letI := pencilAlgebra familyTwo familyTwo_injective
    Module.finrank PencilField PencilSource=Module.finrank (K actualG0Family) (L 31) :=
  (actualPencilDegree _ _).trans augmented_second_degree

#print axioms actualFirstDegree
#print axioms actualSecondDegree
#print axioms actualPencilFinite
end
end MultiplicationBudget.BReflection.Semilinear
