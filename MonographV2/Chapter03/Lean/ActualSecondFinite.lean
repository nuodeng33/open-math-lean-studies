import SecondRankLocalization
import ActualUnscaledFiniteShared
import ActualFiniteUnique
import ActualGoodPrime
namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option linter.style.haveILetI false

theorem actualSecond_finite_normalized
    (q:PencilPrimes familyTwo familyTwo_special)
    (hgood:actualGood familyTwo familyTwo_special (family₂_sign_fixed _) q)
    (hfinite:actualUnscaledFinite src₂ familyTwo familyTwo_special q) :
    normalizedFinite familyTwo familyTwo_special q := by
  letI : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
  letI : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
  letI := pencilTower familyTwo familyTwo_injective
  letI := actualPencilFinite familyTwo familyTwo_injective
  letI : Algebra.IsSeparable PencilField PencilSource := inferInstance
  letI : Module.IsTorsionFree PencilBase PencilSource :=
    .trans_faithfulSMul PencilBase PencilField PencilSource
  letI : IsDedekindDomain (integralClosure PencilBase PencilSource) :=
    IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource _
  letI : q.val.IsPrime := q.property.1
  letI : q.val.LiesOver (zeroPrime (L 31)) := q.property.2
  have hi : Function.Injective (algebraMap PencilBase (integralClosure PencilBase PencilSource)) := by
    intro a b H
    exact baseEmbedding_injective familyTwo familyTwo_injective (congrArg Subtype.val H)
  letI : FaithfulSMul PencilBase (integralClosure PencilBase PencilSource) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hi
  have hq:q.val≠⊥ := ne_bot_of_le_ne_bot (Ideal.map_ne_bot_of_ne_bot (zeroPrime_ne_bot (L 31)))
    (Ideal.map_le_of_le_comap (q.val.over_def (zeroPrime (L 31))).le)
  let α:=polynomialSign (L 31)
  let σ:=fractionSign P31
  let hc:CommutesBase α σ:=actual_base_commutes familyTwo familyTwo_injective (family₂_sign_fixed _)
  let g:=restrictInvolution α σ hc (fractionSign_involutive P31)
  let hg:=restrict_commutes α σ hc (fractionSign_involutive P31)
  let p:=zeroPrime (L 31)
  let hp:=polynomialSign_baseResidueFixed (L 31)
  change ∃ hfix:primeAction α g hg p hp q=q,fixedResidueAuto α g hg p hp q hfix=1 at hgood
  obtain ⟨hfix,H⟩:=hgood
  have hqfix:q.val.map g.toRingHom=q.val := congrArg Subtype.val hfix
  have hr := fixedLocal_residue α g hg p hp q hfix H
  have hcomm := localSign_field_commutes g σ (fun _=>rfl) q.val hqfix
  have Hb : (primeToField q.val).comp (algebraMap PencilBase (Localization.AtPrime q.val))=baseEmbedding familyTwo familyTwo_injective := by
    apply RingHom.ext
    intro a
    change primeToField q.val (algebraMap PencilBase (Localization.AtPrime q.val) a)=baseEmbedding familyTwo familyTwo_injective a
    rw [primeToField_base]
    rfl
  change ∀ j:Fin 31,∃ a:Localization.AtPrime q.val,primeToField q.val a=scale src₂ trueParam trueNormalized j at hfinite
  change ∀ j:Fin 31,∃ a:Localization.AtPrime q.val,primeToField q.val a=trueNormalized j
  exact second_rank_localized (C0:=↥(integralClosure PencilBase PencilSource)) q.val hq (primeToField q.val) (primeToField_injective q.val) Hb
    (localSign g q.val hqfix) hcomm hr hfinite

theorem actualSecond_finite_good_unique
    (q:PencilPrimes familyTwo familyTwo_special)
    (hgood:actualGood familyTwo familyTwo_special (family₂_sign_fixed _) q)
    (hfinite:actualUnscaledFinite src₂ familyTwo familyTwo_special q) :
    q=actualCenterPrime familyTwo familyTwo_special :=
  actualFinite_unique familyTwo familyTwo_special q (actualSecond_finite_normalized q hgood hfinite)

#print axioms actualSecond_finite_good_unique
end
end MultiplicationBudget.BReflection.Semilinear
