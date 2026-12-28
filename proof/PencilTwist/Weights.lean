module

public import BReflection.InvolutionParity
public import PrimeLocalField
public import PencilTwist.Scale
public import Mathlib.RingTheory.Polynomial.Ideal

@[expose] public section

/-! Choose a place of odd ramification and residue degree and identify
the residue coefficient field using the actual polynomial parameter. -/
namespace MultiplicationBudget.PencilTwist
open Polynomial BReflection BReflection.Semilinear
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000

theorem odd_prime {A K E : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
    [Field K] [Field E] [Algebra A K] [Algebra A E] [Algebra K E]
    [IsFractionRing A K] [IsScalarTower A K E] [FiniteDimensional K E] [Algebra.IsSeparable K E]
    (p : Ideal A) [p.IsPrime] (h : Odd (Module.finrank K E)) :
    ∃ q : p.primesOver (integralClosure A E),
      Odd (q.val.ramificationIdx A) ∧ Odd (q.val.inertiaDeg A) := by
  obtain ⟨inst,hd⟩ := normalization_mass A K E p
  let := inst
  let w := fun q : p.primesOver (integralClosure A E) =>
    q.val.ramificationIdx A * q.val.inertiaDeg A
  by_contra hn
  have he : Even (∑ q, w q) := by
    apply even_weight_sum _ id w (fun _ => rfl) (fun _ hm => hm) (fun _ => rfl)
    intro q _ _
    apply Nat.not_odd_iff_even.mp
    exact fun hq => hn ⟨q,Nat.odd_mul.mp hq⟩
  exact Nat.not_even_iff_odd.mpr h (hd ▸ he)

def origin (F : Type) [Field F] : Ideal F[X] := RingHom.ker (constantCoeff : F[X] →+* F)

variable {F : Type} [Field F]

theorem origin_surjective : Function.Surjective (constantCoeff : F[X] →+* F) :=
  fun a => ⟨C a,by simp⟩

instance origin_max : (origin F).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ origin_surjective

lemma origin_span : origin F = Ideal.span {(X : F[X])} := ker_constantCoeff
lemma origin_ne : origin F ≠ ⊥ := by
  rw [origin_span]
  exact fun h => X_ne_zero (Ideal.span_singleton_eq_bot.mp h)

variable {C₀ : Type} [CommRing C₀] [Algebra F[X] C₀]
variable (Q : Ideal C₀) [Q.IsMaximal] [Q.LiesOver (origin F)]
local notation "T" => Localization.AtPrime Q
local notation "κ" => IsLocalRing.ResidueField T

def ground : F →+* T := (algebraMap F[X] T).comp C

lemma local_X_zero : IsLocalRing.residue T (algebraMap F[X] T X) = 0 := by
  have hx : algebraMap F[X] C₀ X ∈ Q := by
    change X ∈ Q.comap (algebraMap F[X] C₀)
    rw [← Ideal.under,← Q.over_def (origin F),origin_span]
    exact Ideal.subset_span (Set.mem_singleton _)
  rw [IsScalarTower.algebraMap_apply F[X] C₀ T]
  apply (IsLocalRing.residue_eq_zero_iff _).mpr
  exact fun hu => (IsLocalization.AtPrime.isUnit_to_map_iff T Q _).mp hu hx

theorem residue_of_parameter :
    ((IsLocalRing.residue T).comp (ground (F:=F) Q)).comp constantCoeff =
      (IsLocalRing.residue T).comp (algebraMap F[X] T) := by
  apply Polynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply,show constantCoeff (C a) = a by simp]
    rfl
  · rw [RingHom.comp_apply,show constantCoeff (X : F[X]) = 0 by simp,map_zero,RingHom.comp_apply,local_X_zero]

theorem residue_degree :
    letI := ((IsLocalRing.residue T).comp (ground (F:=F) Q)).toAlgebra
    Q.inertiaDeg F[X] = Module.finrank F κ := by
  let := ((IsLocalRing.residue T).comp (ground (F:=F) Q)).toAlgebra
  let e : (F[X] ⧸ origin F) ≃+* F :=
    RingHom.quotientKerEquivOfSurjective origin_surjective
  let r : (C₀ ⧸ Q) ≃+* κ := (IsLocalization.AtPrime.equivQuotMaximalIdeal Q T).toRingEquiv
  rw [Ideal.inertiaDeg_eq_of_isMaximal (origin F) Q]
  apply Algebra.finrank_eq_of_equiv_equiv e r
  apply RingHom.ext
  intro b
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective b
  have h := DFunLike.congr_fun (residue_of_parameter (F:=F) Q) p
  change algebraMap F κ (constantCoeff p) = IsLocalRing.residue T (algebraMap F[X] T p) at h
  rw [IsScalarTower.algebraMap_apply F[X] C₀ T] at h
  exact h

#print axioms odd_prime
#print axioms residue_degree
end
end MultiplicationBudget.PencilTwist
