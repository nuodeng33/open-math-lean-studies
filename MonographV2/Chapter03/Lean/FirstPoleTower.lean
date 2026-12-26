import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Refining a set of places in a finite flat tower. The function on the
middle primes is evaluated on the contraction of each top prime. This
keeps the ramification indices and the residue degrees in the count. -/
namespace MultiplicationBudget.BReflection.GeometricMass
open Ideal
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C]
    (p : Ideal A)

def contract (B : Type) [CommRing B] [Algebra A B] [Algebra B C] [IsScalarTower A B C]
    (P : p.primesOver C) : p.primesOver B :=
  primesOver.mk p (P.val.under B)

def forgetMiddle (t : Σ q : p.primesOver B, q.val.primesOver C) : p.primesOver C :=
  ⟨t.2.val, t.2.property.1, LiesOver.trans t.2.val t.1.val p⟩

theorem contract_forget (q : p.primesOver B) (P : q.val.primesOver C) :
    contract p B (forgetMiddle p ⟨q,P⟩) = q := by
  apply Subtype.ext
  exact (over_def P.val q.val).symm

theorem forget_bijective : Function.Bijective (forgetMiddle (B:=B) (C:=C) p) := by
  constructor
  · rintro ⟨q,P⟩ ⟨q',P'⟩ h
    have e : q = q' := (contract_forget p q P).symm.trans
      ((congrArg (contract p B) h).trans (contract_forget p q' P'))
    subst q'
    have eq : P = P' := Subtype.ext (congrArg (fun R : p.primesOver C => R.val) h)
    rw [eq]
  · intro P
    exact ⟨⟨contract p B P,⟨P.val,P.property.1,⟨rfl⟩⟩⟩,rfl⟩

variable [IsDomain B] [Module.Flat B C] [Module.Finite B C]

theorem fiber_weight (q : p.primesOver B) [Fintype (q.val.primesOver C)] :
    (∑ P : q.val.primesOver C, P.val.ramificationIdx A * P.val.inertiaDeg A) =
      (q.val.ramificationIdx A * q.val.inertiaDeg A) * Module.finrank B C := by
  rw [← Ideal.sum_ramification_inertia_eq_finrank q.val C,Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Ideal.ramificationIdx_tower (R:=A) q.val P.val,
    Ideal.inertiaDeg_tower (R:=A) q.val P.val]
  ac_rfl

theorem weighted_tower [Fintype (p.primesOver B)] [Fintype (p.primesOver C)]
    [∀ q : p.primesOver B, Fintype (q.val.primesOver C)] (w : p.primesOver B → ℕ) :
    (∑ P : p.primesOver C, w (contract p B P) * (P.val.ramificationIdx A * P.val.inertiaDeg A)) =
      (∑ q : p.primesOver B, w q * (q.val.ramificationIdx A * q.val.inertiaDeg A)) *
        Module.finrank B C := by
  let e := Equiv.ofBijective _ (forget_bijective (B:=B) (C:=C) p)
  let F := fun P : p.primesOver C =>
    w (contract p B P) * (P.val.ramificationIdx A * P.val.inertiaDeg A)
  change (∑ P, F P) = _
  rw [← Equiv.sum_comp e F,Fintype.sum_sigma,Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [mul_assoc,← fiber_weight (C:=C) p q,Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  change w (contract p B (forgetMiddle p ⟨q,P⟩)) * _ = _
  rw [contract_forget]
  rfl

#print axioms forget_bijective
#print axioms fiber_weight
#print axioms weighted_tower
end
end MultiplicationBudget.BReflection.GeometricMass
