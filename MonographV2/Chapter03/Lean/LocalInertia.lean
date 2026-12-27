import ActualPencilMass
import BReflection.InvolutionParity
import Mathlib.RingTheory.DedekindDomain.Dvr
namespace MultiplicationBudget.BReflection.Semilinear
open Localization
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option linter.style.haveILetI false
variable {C:Type} [CommRing C]

lemma comap_of_fixed (g:C≃+*C) (q:Ideal C) (h:q.map g.toRingHom=q) :
    q=q.comap g.toRingHom := by
  conv_rhs => rw [←h]
  exact (Ideal.comap_map_of_bijective g.toRingHom g.bijective).symm

def localSign (g:C≃+*C) (q:Ideal C) [q.IsPrime] (h:q.map g.toRingHom=q) :
    Localization.AtPrime q ≃+* Localization.AtPrime q :=
  Localization.localRingEquiv q q g (comap_of_fixed g q h)

lemma localSign_map (g:C≃+*C) (q:Ideal C) [q.IsPrime] (h:q.map g.toRingHom=q) (x:C) :
    localSign g q h (algebraMap C (Localization.AtPrime q) x)=algebraMap C (Localization.AtPrime q) (g x) :=
  Localization.localRingHom_to_map _ _ _ (comap_of_fixed g q h) x

lemma localSign_involutive (g:C≃+*C) (q:Ideal C) [q.IsPrime] (h:q.map g.toRingHom=q)
    (hg:Function.Involutive g) : Function.Involutive (localSign g q h) := by
  let T:=localSign g q h
  have H : T.toRingHom.comp T.toRingHom=RingHom.id _ := by
    apply IsLocalization.ringHom_ext q.primeCompl
    apply RingHom.ext
    intro x
    change T (T (algebraMap C (Localization.AtPrime q) x))=_
    simp only [T,localSign_map]
    rw [hg x]
    rfl
  intro x
  exact DFunLike.congr_fun H x

lemma localSign_residue_fixed (g:C≃+*C) (q:Ideal C) [q.IsMaximal] (h:q.map g.toRingHom=q)
    (hr:∀ x,Ideal.Quotient.mk q (g x)=Ideal.Quotient.mk q x) :
    ∀ x,IsLocalRing.residue (Localization.AtPrime q) (localSign g q h x)=IsLocalRing.residue (Localization.AtPrime q) x := by
  let r:=IsLocalRing.residue (Localization.AtPrime q)
  have H : r.comp (localSign g q h).toRingHom=r := by
    apply IsLocalization.ringHom_ext q.primeCompl
    apply RingHom.ext
    intro x
    change r (localSign g q h (algebraMap C (Localization.AtPrime q) x))=r (algebraMap C (Localization.AtPrime q) x)
    rw [localSign_map]
    exact congrArg (IsLocalization.AtPrime.equivQuotMaximalIdeal q (Localization.AtPrime q)) (hr x)
  exact DFunLike.congr_fun H

variable {A:Type} [CommRing A] [Algebra A C]
theorem fixedLocal_residue (α:A≃+*A) (g:C≃+*C) (hc:CommutesBase α g)
    [Algebra.IsIntegral A C] (p:Ideal A) [p.IsMaximal] (hp:BaseResidueFixed α p)
    (q:p.primesOver C) (hfix:primeAction α g hc p hp q=q)
    (hgood:fixedResidueAuto α g hc p hp q hfix=1) :
    letI := q.property.1
    ∀ x,IsLocalRing.residue (Localization.AtPrime q.val)
      (localSign g q.val (congrArg Subtype.val hfix) x)=IsLocalRing.residue (Localization.AtPrime q.val) x := by
  letI := q.property.1
  letI := q.property.2
  haveI : q.val.IsMaximal:=Ideal.IsMaximal.of_liesOver_isMaximal q.val p
  apply localSign_residue_fixed
  intro x
  have H := DFunLike.congr_fun hgood (Ideal.Quotient.mk q.val x)
  exact H

#print axioms fixedLocal_residue
#print axioms localSign_involutive
end
end MultiplicationBudget.BReflection.Semilinear
