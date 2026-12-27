import PrimeLocalField
import LocalInertia

namespace MultiplicationBudget.BReflection.Semilinear
noncomputable section
set_option maxHeartbeats 1000000
variable {A F : Type} [CommRing A] [Field F] [Algebra A F]
local notation "C" => integralClosure A F

theorem localSign_field_commutes (g : C ≃+* C) (σ : F ≃+* F)
    (h : ∀ x : C, (g x).val = σ x.val) (q : Ideal C) [q.IsPrime]
    (hq : q.map g.toRingHom = q) (x : Localization.AtPrime q) :
    primeToField q (localSign g q hq x) = σ (primeToField q x) := by
  have he : (primeToField q).comp (localSign g q hq).toRingHom =
      σ.toRingHom.comp (primeToField q) := by
    apply IsLocalization.ringHom_ext q.primeCompl
    apply RingHom.ext
    intro a
    change primeToField q (localSign g q hq (algebraMap C (Localization.AtPrime q) a)) =
      σ (primeToField q (algebraMap C (Localization.AtPrime q) a))
    rw [localSign_map,primeToField_map,primeToField_map,h]
  exact DFunLike.congr_fun he x

#print axioms localSign_field_commutes
end
end MultiplicationBudget.BReflection.Semilinear
