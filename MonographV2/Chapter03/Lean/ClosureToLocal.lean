import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.AtPrime.Basic
namespace MultiplicationBudget.BReflection.Semilinear
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 6000
variable {A R F:Type} [CommRing A] [CommRing R]
  [Field F] [Algebra A R] [Algebra A F] [Algebra R F] [IsScalarTower A R F]
  [IsFractionRing R F] [IsIntegrallyClosed R]

def chooseIntegral (x:integralClosure A F) : R :=
  Classical.choose (IsIntegrallyClosed.algebraMap_eq_of_integral (IsIntegral.tower_top (R:=A) (A:=R) x.property))
lemma chooseIntegral_spec (x:integralClosure A F) :
    algebraMap R F (chooseIntegral x)=x.val :=
  Classical.choose_spec (IsIntegrallyClosed.algebraMap_eq_of_integral (IsIntegral.tower_top (R:=A) (A:=R) x.property))

/-- Every element integral over the base lies in every normal valuation ring
of the original fraction field which contains the base. -/
def closureToLocal : integralClosure A F→+*R where
  toFun:=chooseIntegral
  map_zero' := (IsFractionRing.injective R F) (by rw [chooseIntegral_spec,map_zero];rfl)
  map_one' := (IsFractionRing.injective R F) (by rw [chooseIntegral_spec,map_one];rfl)
  map_add' x y := (IsFractionRing.injective R F) (by rw [chooseIntegral_spec,map_add,chooseIntegral_spec,chooseIntegral_spec];rfl)
  map_mul' x y := (IsFractionRing.injective R F) (by rw [chooseIntegral_spec,map_mul,chooseIntegral_spec,chooseIntegral_spec];rfl)

lemma closureToLocal_spec (x:integralClosure A F) :
    algebraMap R F (closureToLocal x)=x.val := chooseIntegral_spec x
lemma closureToLocal_injective : Function.Injective (closureToLocal (A:=A) (R:=R) (F:=F)) := by
  intro x y h
  apply Subtype.ext
  rw [←closureToLocal_spec (R:=R) x,←closureToLocal_spec (R:=R) y,h]
lemma closureToLocal_base (a:A) :
    closureToLocal (algebraMap A (integralClosure A F) a)=algebraMap A R a := by
  apply IsFractionRing.injective R F
  rw [closureToLocal_spec,←IsScalarTower.algebraMap_apply A R F]
  rfl

variable [IsLocalRing R]
def centerPrime (A R F:Type) [CommRing A] [CommRing R] [Field F]
    [Algebra A R] [Algebra A F] [Algebra R F] [IsScalarTower A R F]
    [IsFractionRing R F] [IsIntegrallyClosed R] [IsLocalRing R] : Ideal (integralClosure A F) :=
  (IsLocalRing.maximalIdeal R).comap closureToLocal
instance : (centerPrime A R F).IsPrime := Ideal.IsPrime.comap _

lemma centerPrime_liesOver (p:Ideal A)
    (hp:(IsLocalRing.maximalIdeal R).comap (algebraMap A R)=p) : (centerPrime A R F).LiesOver p := by
  constructor
  symm
  rw [←hp]
  change ((IsLocalRing.maximalIdeal R).comap closureToLocal).comap (algebraMap A (integralClosure A F)) =_
  rw [Ideal.comap_comap]
  congr 1
  apply RingHom.ext
  exact closureToLocal_base

def centerToLocal : Localization.AtPrime (centerPrime A R F)→+*R :=
  IsLocalization.lift (M:=(centerPrime A R F).primeCompl) (g:=closureToLocal) (fun a=>by
    by_contra H
    exact a.property H)

lemma centerToLocal_map (x:integralClosure A F) :
    centerToLocal (algebraMap _ (Localization.AtPrime (centerPrime A R F)) x)=closureToLocal (R:=R) x :=
  IsLocalization.lift_eq _ _

instance : IsLocalHom (centerToLocal (A:=A) (R:=R) (F:=F)) := by
  constructor
  intro x hx
  obtain ⟨r,s,rfl⟩:=IsLocalization.exists_mk'_eq (centerPrime A R F).primeCompl x
  rw [IsLocalization.AtPrime.isUnit_mk'_iff]
  intro hr
  have H : IsUnit (closureToLocal (R:=R) r) := by
    have hs := IsLocalization.mk'_spec (Localization.AtPrime (centerPrime A R F)) r s
    have h := congrArg (centerToLocal (A:=A) (R:=R) (F:=F)) hs
    rw [map_mul,centerToLocal_map,centerToLocal_map] at h
    have hu : IsUnit (closureToLocal (R:=R) s.val) := by
      by_contra H
      exact s.property H
    exact h ▸ hx.mul hu
  exact hr H

#print axioms closureToLocal_spec
#print axioms centerPrime_liesOver
end
end MultiplicationBudget.BReflection.Semilinear
