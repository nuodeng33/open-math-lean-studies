import ActualFiniteCenter
import CenterMassLocal
namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option linter.style.haveILetI false

lemma finiteCenterBaseMap_X (f:Fin 31→PolySource) (hs:Function.Injective (familySpecial f)) :
    finiteCenterBaseMap f hs X=algebraMap PencilBase FiniteCenterRing X := by
  have H := finiteCenterBaseMap_poly f hs (X:PolySource)
  change finiteCenterBaseMap f hs (Polynomial.map (algebraMap P31 (L 31)) X) =
    algebraMap PencilBase FiniteCenterRing (Polynomial.map (algebraMap P31 (L 31)) (familyPolySub f X)) at H
  simpa only [map_X,polySub_X] using H
lemma actualCenter_mapMax (f:Fin 31→PolySource) (hs:Function.Injective (familySpecial f)) :
    (zeroPrime (L 31)).map (finiteCenterBaseMap f hs)=IsLocalRing.maximalIdeal FiniteCenterRing := by
  rw [←Localization.AtPrime.map_eq_maximalIdeal (I:=zeroPrime (L 31))]
  change (Ideal.span {(X:PencilBase)}).map (finiteCenterBaseMap f hs)=
    (Ideal.span {(X:PencilBase)}).map (algebraMap PencilBase FiniteCenterRing)
  rw [Ideal.map_span,Ideal.map_span,Set.image_singleton,Set.image_singleton,finiteCenterBaseMap_X]

theorem actualCenter_ramification_one (f:Fin 31→PolySource) (hs:Function.Injective (familySpecial f)) :
    letI := pencilBaseAlgebra f (polySub_injective f hs)
    @Ideal.ramificationIdx (integralClosure PencilBase PencilSource) _ (actualCenterPrime f hs).val PencilBase _ _=1 := by
  letI : Algebra PencilBase PencilSource := pencilBaseAlgebra f (polySub_injective f hs)
  letI : Algebra PencilField PencilSource := pencilAlgebra f (polySub_injective f hs)
  letI := pencilTower f (polySub_injective f hs)
  letI := actualPencilFinite f (polySub_injective f hs)
  letI : Algebra.IsSeparable PencilField PencilSource := inferInstance
  letI : Module.IsTorsionFree PencilBase PencilSource :=
    .trans_faithfulSMul PencilBase PencilField PencilSource
  letI : IsDedekindDomain (integralClosure PencilBase PencilSource) :=
    IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource _
  letI : Algebra PencilBase FiniteCenterRing := actualCenterBaseAlg f hs
  letI : Algebra FiniteCenterRing PencilSource := finiteCenterAlg
  letI : @IsScalarTower PencilBase FiniteCenterRing PencilSource
      (actualCenterBaseAlg f hs).toSMul finiteCenterAlg.toSMul
      (pencilBaseAlgebra f (polySub_injective f hs)).toSMul := actualCenterTower f hs
  letI : IsFractionRing FiniteCenterRing PencilSource := finiteCenterFraction
  let q:=actualCenterPrime f hs
  letI : q.val.IsPrime := q.property.1
  letI : q.val.LiesOver (zeroPrime (L 31)) := q.property.2
  have hi : Function.Injective (algebraMap PencilBase (integralClosure PencilBase PencilSource)) := by
    intro a b h
    exact baseEmbedding_injective f (polySub_injective f hs) (congrArg Subtype.val h)
  letI : FaithfulSMul PencilBase (integralClosure PencilBase PencilSource) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hi
  have hq : q.val≠⊥ := ne_bot_of_le_ne_bot
    (Ideal.map_ne_bot_of_ne_bot (zeroPrime_ne_bot (L 31)))
    (Ideal.map_le_of_le_comap (q.val.over_def (zeroPrime (L 31))).le)
  letI : (centerPrime PencilBase FiniteCenterRing PencilSource).LiesOver (zeroPrime (L 31)) := q.property.2
  exact centerRamification_one (K:=PencilField) (A:=PencilBase) (R:=FiniteCenterRing) (F:=PencilSource)
    (zeroPrime (L 31)) hq (actualCenter_mapMax f hs)

#print axioms actualCenter_ramification_one
end
end MultiplicationBudget.BReflection.Semilinear
