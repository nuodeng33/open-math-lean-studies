import PencilFieldIso
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Localization.LocalizationLocalization
namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option linter.style.haveILetI false
attribute [local instance] Polynomial.algebra

abbrev FiniteCenterRing := Localization.AtPrime (zeroPrime (L 31))

def sourceToDVR : PolySource→+*FiniteCenterRing :=
  (algebraMap PencilBase FiniteCenterRing).comp (algebraMap PolySource PencilBase)

lemma dvr_nonzero (p:PolySource) (hp:p≠0) : sourceToDVR p≠0 := by
  have hi : Function.Injective (algebraMap PencilBase FiniteCenterRing) :=
    IsLocalization.injective _ (zeroPrime (L 31)).primeCompl_le_nonZeroDivisors
  exact map_ne_zero_iff sourceToDVR (hi.comp canonicalPoly_injective) |>.2 hp

lemma sourceToDVR_unit (p:PolySource) (hp:p.eval 0≠0) :
    IsUnit (sourceToDVR p) := by
  apply (IsLocalization.AtPrime.isUnit_to_map_iff FiniteCenterRing (zeroPrime (L 31)) _).2
  change algebraMap PolySource PencilBase p ∉ zeroPrime (L 31)
  rw [zeroPrime,Ideal.mem_span_singleton,X_dvd_iff]
  change (p.map (algebraMap P31 (L 31))).coeff 0≠0
  rw [coeff_map,map_ne_zero_iff _ (IsFractionRing.injective _ _),coeff_zero_eq_eval_zero]
  exact hp

def finiteCenterBaseMap (f:Fin 31→PolySource) (hs:Function.Injective (familySpecial f)) :
    PencilBase→+*FiniteCenterRing :=
  IsLocalization.lift (M:=(nonZeroDivisors P31).map (C:P31→+*PolySource))
    (g:=sourceToDVR.comp (familyPolySub f)) (fun a=>by
      obtain ⟨r,hr,h⟩:=a.property
      have hr0 := mem_nonZeroDivisors_iff_ne_zero.mp hr
      change IsUnit (sourceToDVR (familyPolySub f a.val))
      refine sourceToDVR_unit _ ?_
      have H := DFunLike.congr_fun (polySub_special f) a.val
      change (familyPolySub f a.val).eval 0=familySpecial f (a.val.eval 0) at H
      rw [H,←h,eval_C,map_ne_zero_iff _ hs]
      exact hr0)

lemma finiteCenterBaseMap_poly (f:Fin 31→PolySource) (hs:Function.Injective (familySpecial f)) (p:PolySource) :
    finiteCenterBaseMap f hs (algebraMap PolySource PencilBase p)=
      sourceToDVR (familyPolySub f p) :=
  IsLocalization.lift_eq _ _

def finiteCenterToField : FiniteCenterRing→+*PencilSource :=
  IsLocalization.lift (M:=(zeroPrime (L 31)).primeCompl) (g:=baseEmbedding idFamily id_family_inj)
    (fun a=>isUnit_iff_ne_zero.mpr (by
      exact map_ne_zero_iff _ (baseEmbedding_injective idFamily id_family_inj) |>.2
        (fun h=>a.property (h ▸ (zero_mem _)))))

lemma finiteCenterToField_map (a:PencilBase) :
    finiteCenterToField (algebraMap PencilBase FiniteCenterRing a)=baseEmbedding idFamily id_family_inj a :=
  IsLocalization.lift_eq _ _

lemma finiteCenterToField_poly (p:PolySource) :
    finiteCenterToField (sourceToDVR p)=algebraMap PolySource PencilSource p := by
  change finiteCenterToField (algebraMap PencilBase FiniteCenterRing (algebraMap PolySource PencilBase p))=_
  rw [finiteCenterToField_map,baseEmbedding_poly]
  simp [polynomialEmbedding,id_family_sub]

theorem actual_base_in_finiteCenter (f:Fin 31→PolySource) (hs:Function.Injective (familySpecial f)) :
    finiteCenterToField.comp (finiteCenterBaseMap f hs)=baseEmbedding f (polySub_injective f hs) := by
  apply IsLocalization.ringHom_ext (M:=(nonZeroDivisors P31).map (C:P31→+*PolySource))
  apply RingHom.ext
  intro p
  change finiteCenterToField (finiteCenterBaseMap f hs (algebraMap PolySource PencilBase p))=baseEmbedding f (polySub_injective f hs) (algebraMap PolySource PencilBase p)
  rw [finiteCenterBaseMap_poly,finiteCenterToField_poly,baseEmbedding_poly]
  rfl

lemma finiteCenterToField_injective : Function.Injective finiteCenterToField := by
  apply (IsLocalization.lift_injective_iff _).2
  intro x y
  constructor
  · intro H
    have h := IsLocalization.injective FiniteCenterRing (zeroPrime (L 31)).primeCompl_le_nonZeroDivisors H
    rw [h]
  · intro H
    rw [baseEmbedding_injective _ _ H]

instance : IsDiscreteValuationRing FiniteCenterRing :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain PencilBase
    (zeroPrime_ne_bot (L 31)) _

@[instance_reducible] def finiteCenterAlg : Algebra FiniteCenterRing PencilSource := finiteCenterToField.toAlgebra
lemma finiteCenterTower :
    letI : Algebra PencilBase PencilSource := (baseEmbedding idFamily id_family_inj).toAlgebra
    letI := finiteCenterAlg
    IsScalarTower PencilBase FiniteCenterRing PencilSource := by
  letI : Algebra PencilBase PencilSource := (baseEmbedding idFamily id_family_inj).toAlgebra
  letI := finiteCenterAlg
  exact IsScalarTower.of_algebraMap_eq fun a=>(finiteCenterToField_map a).symm

#print axioms actual_base_in_finiteCenter
#print axioms finiteCenterToField_injective
end
end MultiplicationBudget.BReflection.Semilinear
