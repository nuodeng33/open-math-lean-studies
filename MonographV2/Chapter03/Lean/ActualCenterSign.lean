import ActualFiniteCenter
import LocalInertia
import CenterGoodPrime
namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.style.haveILetI false

def finiteCenterSign : FiniteCenterRing≃+*FiniteCenterRing :=
  localSign (polynomialSign (L 31)) (zeroPrime (L 31))
    (base_map _ _ (polynomialSign_baseResidueFixed (L 31)))

theorem finiteCenterSign_commutes :
    (fractionSign P31).toRingHom.comp finiteCenterToField =
      finiteCenterToField.comp finiteCenterSign.toRingHom := by
  apply IsLocalization.ringHom_ext (M:=(zeroPrime (L 31)).primeCompl)
  apply RingHom.ext
  intro a
  change fractionSign P31 (finiteCenterToField (algebraMap PencilBase FiniteCenterRing a))=
    finiteCenterToField (finiteCenterSign (algebraMap PencilBase FiniteCenterRing a))
  rw [finiteCenterToField_map]
  change _=finiteCenterToField (localSign (polynomialSign (L 31)) (zeroPrime (L 31)) _
    (algebraMap PencilBase FiniteCenterRing a))
  rw [localSign_map,finiteCenterToField_map]
  exact DFunLike.congr_fun (actual_base_commutes idFamily id_family_inj
    (fun i=> polynomialSign_C (MvPolynomial.X i:P31))) a

theorem finiteCenterSign_residue (x:FiniteCenterRing) :
    IsLocalRing.residue FiniteCenterRing (finiteCenterSign x)=IsLocalRing.residue FiniteCenterRing x :=
  localSign_residue_fixed (polynomialSign (L 31)) (zeroPrime (L 31)) _
    (polynomialSign_baseResidueFixed (L 31)) x

theorem actualCenter_good (f:Fin 31→PolySource) (hs:Function.Injective (familySpecial f))
    (hSign:∀ i,polynomialSign P31 (f i)=f i) :
    letI := pencilBaseAlgebra f (polySub_injective f hs)
    let p:=zeroPrime (L 31)
    let α:=polynomialSign (L 31)
    let σ:=fractionSign P31
    let hc:CommutesBase α σ:=actual_base_commutes f (polySub_injective f hs) hSign
    let g:=restrictInvolution α σ hc (fractionSign_involutive P31)
    let hg:=restrict_commutes α σ hc (fractionSign_involutive P31)
    let hp:=polynomialSign_baseResidueFixed (L 31)
    let q:=actualCenterPrime f hs
    ∃ hfix:primeAction α g hg p hp q=q, fixedResidueAuto α g hg p hp q hfix=1 := by
  letI : Algebra PencilBase PencilSource := pencilBaseAlgebra f (polySub_injective f hs)
  letI : Algebra PencilBase FiniteCenterRing := actualCenterBaseAlg f hs
  letI : Algebra FiniteCenterRing PencilSource := finiteCenterAlg
  letI : @IsScalarTower PencilBase FiniteCenterRing PencilSource
      (actualCenterBaseAlg f hs).toSMul finiteCenterAlg.toSMul
      (pencilBaseAlgebra f (polySub_injective f hs)).toSMul := actualCenterTower f hs
  letI : IsFractionRing FiniteCenterRing PencilSource := finiteCenterFraction
  let C:=integralClosure PencilBase PencilSource
  let α:=polynomialSign (L 31)
  let σ:=fractionSign P31
  let p:=zeroPrime (L 31)
  let hp := polynomialSign_baseResidueFixed (L 31)
  let hc:CommutesBase α σ:=actual_base_commutes f (polySub_injective f hs) hSign
  let g:=restrictInvolution α σ hc (fractionSign_involutive P31)
  let hg:=restrict_commutes α σ hc (fractionSign_involutive P31)
  let q:=actualCenterPrime f hs
  have H : ∀ x:C,closureToLocal (R:=FiniteCenterRing) (g x)=finiteCenterSign (closureToLocal (R:=FiniteCenterRing) x) := by
    intro x
    apply IsFractionRing.injective FiniteCenterRing PencilSource
    rw [closureToLocal_spec]
    change (g x).val=finiteCenterToField (finiteCenterSign (closureToLocal (R:=FiniteCenterRing) x))
    have H0 := DFunLike.congr_fun finiteCenterSign_commutes (closureToLocal (R:=FiniteCenterRing) x)
    change σ (finiteCenterToField (closureToLocal (R:=FiniteCenterRing) x)) =
      finiteCenterToField (finiteCenterSign (closureToLocal (R:=FiniteCenterRing) x)) at H0
    rw [←H0]
    change _=σ (algebraMap FiniteCenterRing PencilSource (closureToLocal (R:=FiniteCenterRing) x))
    rw [closureToLocal_spec]
    rfl
  exact center_good_prime α g finiteCenterSign hg p hp q rfl H finiteCenterSign_residue

#print axioms actualCenter_good
end
end MultiplicationBudget.BReflection.Semilinear
