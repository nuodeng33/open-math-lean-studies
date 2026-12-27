import FiniteCenterResidue
import ActualPencilDegree
import ClosureToLocal
import SameFractionLocal
namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option linter.style.haveILetI false

lemma familyOne_special : Function.Injective (familySpecial familyOne) := by
  change Function.Injective (MvPolynomial.aeval (fun i=>(familyOne i).eval 0):P31→ₐ[ℚ]P31)
  have H : (fun i=>(familyOne i).eval 0)=actualG0Family := by
    funext i;exact first_special _ _
  rw [H]
  exact algebraicIndependent_iff_injective_aeval.1 actualG0_independent
lemma familyTwo_special : Function.Injective (familySpecial familyTwo) := by
  change Function.Injective (MvPolynomial.aeval (fun i=>(familyTwo i).eval 0):P31→ₐ[ℚ]P31)
  have H : (fun i=>(familyTwo i).eval 0)=MF25.BQuarterTwist.actualHFamily := by
    funext i;exact second_special _ _
  rw [H]
  exact algebraicIndependent_iff_injective_aeval.1 MF25.BQuarterTwist.actualH_independent

@[instance_reducible] def actualCenterBaseAlg (f:Fin 31→PolySource)
    (hs:Function.Injective (familySpecial f)) : Algebra PencilBase FiniteCenterRing :=
  (finiteCenterBaseMap f hs).toAlgebra

lemma actualCenterTower (f:Fin 31→PolySource) (hs:Function.Injective (familySpecial f)) :
    @IsScalarTower PencilBase FiniteCenterRing PencilSource
      (actualCenterBaseAlg f hs).toSMul finiteCenterAlg.toSMul
      (pencilBaseAlgebra f (polySub_injective f hs)).toSMul := by
  letI : Algebra PencilBase FiniteCenterRing := actualCenterBaseAlg f hs
  letI : Algebra PencilBase PencilSource := pencilBaseAlgebra f (polySub_injective f hs)
  letI : Algebra FiniteCenterRing PencilSource := finiteCenterAlg
  refine IsScalarTower.of_algebraMap_eq (R:=PencilBase) (S:=FiniteCenterRing) (A:=PencilSource) ?_
  intro a
  change baseEmbedding f (polySub_injective f hs) a=finiteCenterToField (finiteCenterBaseMap f hs a)
  exact (DFunLike.congr_fun (actual_base_in_finiteCenter f hs) a).symm

lemma actualCenter_under (f:Fin 31→PolySource) (hs:Function.Injective (familySpecial f)) :
    letI : Algebra PencilBase FiniteCenterRing := actualCenterBaseAlg f hs
    (IsLocalRing.maximalIdeal FiniteCenterRing).comap (algebraMap PencilBase FiniteCenterRing)=zeroPrime (L 31) := by
  letI : Algebra PencilBase FiniteCenterRing := actualCenterBaseAlg f hs
  have H : Function.Injective (specialFieldEmbedding f hs) := (specialFieldEmbedding f hs).injective
  change (IsLocalRing.maximalIdeal FiniteCenterRing).comap (finiteCenterBaseMap f hs)=_
  rw [← finiteCenterResidue_ker,RingHom.comap_ker,finiteCenter_special]
  rw [RingHom.ker_comp_of_injective _ H]
  exact Polynomial.ker_constantCoeff

def actualCenterPrime (f:Fin 31→PolySource) (hs:Function.Injective (familySpecial f)) :
    letI : Algebra PencilBase PencilSource := pencilBaseAlgebra f (polySub_injective f hs)
    (zeroPrime (L 31)).primesOver (integralClosure PencilBase PencilSource) := by
  letI : Algebra PencilBase FiniteCenterRing := actualCenterBaseAlg f hs
  letI : Algebra PencilBase PencilSource := pencilBaseAlgebra f (polySub_injective f hs)
  letI : Algebra FiniteCenterRing PencilSource := finiteCenterAlg
  letI : @IsScalarTower PencilBase FiniteCenterRing PencilSource
      (actualCenterBaseAlg f hs).toSMul finiteCenterAlg.toSMul
      (pencilBaseAlgebra f (polySub_injective f hs)).toSMul := actualCenterTower f hs
  letI : IsFractionRing FiniteCenterRing PencilSource := finiteCenterFraction
  refine ⟨@centerPrime PencilBase FiniteCenterRing PencilSource _ _ _ (actualCenterBaseAlg f hs) (pencilBaseAlgebra f (polySub_injective f hs)) finiteCenterAlg (actualCenterTower f hs) finiteCenterFraction inferInstance inferInstance,?_,?_⟩
  · infer_instance
  · exact @centerPrime_liesOver PencilBase FiniteCenterRing PencilSource _ _ _
      (actualCenterBaseAlg f hs) (pencilBaseAlgebra f (polySub_injective f hs)) finiteCenterAlg
      (actualCenterTower f hs) finiteCenterFraction inferInstance inferInstance
      _ (actualCenter_under f hs)

#print axioms actualCenter_under
#print axioms actualCenterPrime
end
end MultiplicationBudget.BReflection.Semilinear
