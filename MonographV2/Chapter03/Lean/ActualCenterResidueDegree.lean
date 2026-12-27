import ActualCenterRamification
import FiniteCenterSpecialDegree
import CenterInertiaTransport
namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option linter.style.haveILetI false

def targetResidueIso : PencilBase⧸zeroPrime (L 31) ≃+* L 31 :=
  (Ideal.quotEquivOfEq (show zeroPrime (L 31)=RingHom.ker (constantCoeff:PencilBase→+*L 31) from Polynomial.ker_constantCoeff.symm)).trans
    (RingHom.quotientKerEquivOfSurjective (fun r=>⟨C r,by simp⟩))
lemma targetResidueIso_mk (x:PencilBase) :
    targetResidueIso (Ideal.Quotient.mk _ x)=x.coeff 0 := rfl

theorem actualCenter_inertiaDeg (f:Fin 31→PolySource) (hs:Function.Injective (familySpecial f)) :
    letI := pencilBaseAlgebra f (polySub_injective f hs)
    @Ideal.inertiaDeg (integralClosure PencilBase PencilSource) _ (actualCenterPrime f hs).val PencilBase _ _=Module.finrank (K (specialFamily f)) (L 31) := by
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
  letI : q.val.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal (A:=PencilBase) (B:=integralClosure PencilBase PencilSource) q.val (zeroPrime (L 31))
  have hi : Function.Injective (algebraMap PencilBase (integralClosure PencilBase PencilSource)) := by
    intro a b h
    exact baseEmbedding_injective f (polySub_injective f hs) (congrArg Subtype.val h)
  letI : FaithfulSMul PencilBase (integralClosure PencilBase PencilSource) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hi
  have hq : q.val≠⊥ := ne_bot_of_le_ne_bot
    (Ideal.map_ne_bot_of_ne_bot (zeroPrime_ne_bot (L 31)))
    (Ideal.map_le_of_le_comap (q.val.over_def (zeroPrime (L 31))).le)
  letI : (centerPrime PencilBase FiniteCenterRing PencilSource).IsMaximal := inferInstanceAs q.val.IsMaximal
  have H : @Ideal.inertiaDeg (integralClosure PencilBase PencilSource) _ q.val PencilBase _ _=
      @Module.finrank (L 31) (L 31) _ _ (specialResidueAlg f hs).toModule := by
    letI : (centerPrime PencilBase FiniteCenterRing PencilSource).LiesOver (zeroPrime (L 31)) := q.property.2
    letI : Algebra (L 31) (L 31) := specialResidueAlg f hs
    refine center_inertia_transport (K:=PencilField) (A:=PencilBase) (R:=FiniteCenterRing) (F:=PencilSource)
      (zeroPrime (L 31)) hq targetResidueIso finiteCenterResidueEquiv ?_
    intro a
    change specialFieldEmbedding f hs (targetResidueIso (Ideal.Quotient.mk _ a))=
      finiteCenterResidueEquiv (IsLocalRing.residue FiniteCenterRing (finiteCenterBaseMap f hs a))
    rw [targetResidueIso_mk,finiteCenterResidueEquiv_map]
    exact (DFunLike.congr_fun (finiteCenter_special f hs) a).symm
  exact H.trans (actualSpecialDegree f hs)

#print axioms actualCenter_inertiaDeg
end
end MultiplicationBudget.BReflection.Semilinear
