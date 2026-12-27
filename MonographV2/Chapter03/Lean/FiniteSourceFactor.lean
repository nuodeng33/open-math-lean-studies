import FiniteCenterSource
import FiniteSourceIndependence
namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
attribute [local instance] Polynomial.algebra

variable {T:Type} [CommRing T]
def finiteSourceCoeff (s:PolySource→+*T)
    (hu:∀ p:PolySource,p.eval 0≠0→IsUnit (s p)) : PencilBase→+*T :=
  IsLocalization.lift (M:=(nonZeroDivisors P31).map (C:P31→+*PolySource)) (g:=s)
    (fun a=>by
      obtain ⟨r,hr,h⟩:=a.property
      apply hu
      rw [←h,eval_C]
      exact mem_nonZeroDivisors_iff_ne_zero.mp hr)
lemma finiteSourceCoeff_poly (s:PolySource→+*T)
    (hu:∀ p:PolySource,p.eval 0≠0→IsUnit (s p)) (p:PolySource) :
    finiteSourceCoeff s hu (algebraMap PolySource PencilBase p)=s p :=
  IsLocalization.lift_eq _ _

lemma finiteSourceCoeff_unit (s:PolySource→+*T)
    (hu:∀ p:PolySource,p.eval 0≠0→IsUnit (s p)) (a:PencilBase) (ha:a.coeff 0≠0) :
    IsUnit (finiteSourceCoeff s hu a) := by
  obtain ⟨⟨p,b⟩,h⟩ := IsLocalization.surj
    ((nonZeroDivisors P31).map (C:P31→+*PolySource)) a
  have ha' : algebraMap P31 (L 31) (p.eval 0) ≠0 := by
    have H := congrArg (constantCoeff : PencilBase→+*L 31) h
    rw [map_mul] at H
    change a.coeff 0 * ((b.val.map (algebraMap P31 (L 31))).coeff 0)=
      (p.map (algebraMap P31 (L 31))).coeff 0 at H
    have H' : a.coeff 0 * algebraMap P31 (L 31) (b.val.eval 0)=algebraMap P31 (L 31) (p.eval 0) := by
      simpa only [coeff_map,coeff_zero_eq_eval_zero,eval_map,eval₂_at_zero] using H
    rw [←H']
    apply mul_ne_zero ha
    obtain ⟨r,hr,he⟩:=b.property
    rw [←he,eval_C,map_ne_zero_iff _ (IsFractionRing.injective _ _)]
    exact mem_nonZeroDivisors_iff_ne_zero.mp hr
  have hp : p.eval 0≠0 := fun h=>ha' (by rw [h,map_zero])
  have H := congrArg (finiteSourceCoeff s hu) h
  rw [map_mul,finiteSourceCoeff_poly,finiteSourceCoeff_poly] at H
  exact isUnit_of_mul_isUnit_left (H.symm ▸ hu p hp)

def finiteSourceFactor (s:PolySource→+*T)
    (hu:∀ p:PolySource,p.eval 0≠0→IsUnit (s p)) : FiniteCenterRing→+*T :=
  IsLocalization.lift (M:=(zeroPrime (L 31)).primeCompl) (g:=finiteSourceCoeff s hu)
    (fun a=>finiteSourceCoeff_unit s hu a.val (by
      intro H
      apply a.property
      change a.val∈Ideal.span {(X:PencilBase)}
      rw [Ideal.mem_span_singleton,X_dvd_iff]
      exact H))
lemma finiteSourceFactor_map (s:PolySource→+*T)
    (hu:∀ p:PolySource,p.eval 0≠0→IsUnit (s p)) (a:PencilBase) :
    finiteSourceFactor s hu (algebraMap PencilBase FiniteCenterRing a)=finiteSourceCoeff s hu a :=
  IsLocalization.lift_eq _ _
lemma finiteSourceFactor_poly (s:PolySource→+*T)
    (hu:∀ p:PolySource,p.eval 0≠0→IsUnit (s p)) (p:PolySource) :
    finiteSourceFactor s hu (sourceToDVR p)=s p := by
  change finiteSourceFactor s hu (algebraMap PencilBase FiniteCenterRing (algebraMap PolySource PencilBase p))=_
  rw [finiteSourceFactor_map,finiteSourceCoeff_poly]

variable [IsLocalRing T]

theorem finiteSourceFactor_local (s:PolySource→+*T)
    (hu:∀ p:PolySource,p.eval 0≠0→IsUnit (s p))
    (ht:s X∈IsLocalRing.maximalIdeal T) : IsLocalHom (finiteSourceFactor s hu) := by
  constructor
  intro z hz
  by_contra hn
  have H : z∈IsLocalRing.maximalIdeal FiniteCenterRing := hn
  rw [←Localization.AtPrime.map_eq_maximalIdeal (I:=zeroPrime (L 31))] at H
  change z∈(Ideal.span {(X:PencilBase)}).map (algebraMap PencilBase FiniteCenterRing) at H
  rw [Ideal.map_span,Set.image_singleton,Ideal.mem_span_singleton] at H
  obtain ⟨w,hw⟩:=H
  have he : finiteSourceFactor s hu (algebraMap PencilBase FiniteCenterRing X)=s X := by
    have H := finiteSourceFactor_poly s hu (X:PolySource)
    change finiteSourceFactor s hu (algebraMap PencilBase FiniteCenterRing (Polynomial.map (algebraMap P31 (L 31)) X))=_ at H
    rw [map_X] at H
    exact H
  have hd :(finiteSourceFactor s hu) z ∈ IsLocalRing.maximalIdeal T := by
    rw [hw,map_mul,he]
    exact Ideal.mul_mem_right _ _ ht
  exact hd hz

#print axioms finiteSourceFactor_poly
#print axioms finiteSourceFactor_local
end
end MultiplicationBudget.BReflection.Semilinear
