import CenterMassLocal
namespace MultiplicationBudget.BReflection.Semilinear
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.style.haveILetI false
variable {A R K F:Type} [CommRing A] [CommRing R] [IsDomain A] [IsDomain R]
  [Field K] [Field F] [Algebra A K] [Algebra K F] [Algebra A F] [IsScalarTower A K F]
  [Algebra A R] [Algebra R F] [IsScalarTower A R F]
  [IsFractionRing A K] [IsFractionRing R F] [IsIntegrallyClosed R] [IsLocalRing R]
  [IsDedekindDomain (integralClosure A F)] [FiniteDimensional K F]
local notation "C" => integralClosure A F
local notation "q" => centerPrime A R F
variable {E0 E1:Type} [Field E0] [Field E1] [Algebra E0 E1]

include K in
omit [IsDomain R] in
theorem center_inertia_transport (p:Ideal A) [p.IsMaximal]
    [(centerPrime A R F).IsMaximal] [(centerPrime A R F).LiesOver p]
    (hq:q≠⊥) (e0:(A⧸p)≃+*E0) (e1:IsLocalRing.ResidueField R≃+*E1)
    (hcomm:∀ a:A, algebraMap E0 E1 (e0 (Ideal.Quotient.mk p a))=
      e1 (IsLocalRing.residue R (algebraMap A R a))) :
    (centerPrime A R F).inertiaDeg A=Module.finrank E0 E1 := by
  rw [Ideal.inertiaDeg_eq_of_isMaximal p q]
  apply Algebra.finrank_eq_of_equiv_equiv e0 ((centerResidueIso (K:=K) hq).trans e1)
  apply RingHom.ext
  intro x
  obtain ⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
  change algebraMap E0 E1 (e0 (Ideal.Quotient.mk p a))=
    e1 (centerResidueIso (K:=K) hq (Ideal.Quotient.mk q (algebraMap A C a)))
  rw [centerResidueIso_mk,closureToLocal_base]
  exact hcomm a
#print axioms center_inertia_transport
end
end MultiplicationBudget.BReflection.Semilinear
