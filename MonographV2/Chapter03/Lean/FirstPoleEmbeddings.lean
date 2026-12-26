import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.FieldTheory.PrimitiveElement

/-! A coordinate-free action on the embeddings of the middle integral
closure. The middle field need not be normal. Contraction is along the
embedding itself, so changing both it and the top prime leaves the same
middle place. -/
namespace MultiplicationBudget.BReflection.GeometricMass
open Ideal
open scoped Pointwise
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 20000

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C]

def pull (p : Ideal A) (φ : B →ₐ[A] C) (P : p.primesOver C) : p.primesOver B :=
  ⟨P.val.comap (φ : B →+* C),inferInstance,inferInstance⟩

@[instance_reducible] def postAction (A B C : Type) [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] :
    MulAction (C ≃ₐ[A] C) (B →ₐ[A] C) where
  smul g f := g.toAlgHom.comp f
  one_smul f := by ext; rfl
  mul_smul g h f := by ext; rfl

theorem pull_post (p : Ideal A) (φ : B →ₐ[A] C) (P : p.primesOver C) (g : C ≃ₐ[A] C) :
    pull p (g.toAlgHom.comp φ) (g • P) = pull p φ P := by
  apply Subtype.ext
  ext b
  change g • φ b ∈ g • P.val ↔ φ b ∈ P.val
  exact smul_mem_pointwise_smul_iff

section
variable (K L E : Type) [Field K] [Field L] [Field E]
    [Algebra A K] [IsFractionRing A K]
    [Algebra K L] [Algebra A L] [IsScalarTower A K L]
    [Algebra K E] [Algebra A E] [IsScalarTower A K E]
    [Algebra B L] [IsScalarTower A B L] [IsIntegralClosure B A L]
    [Algebra C E] [IsScalarTower A C E] [IsIntegralClosure C A E]
    [Algebra.IsAlgebraic K L]

def restrictEquiv : (L →ₐ[K] E) ≃ (B →ₐ[A] C) where
  toFun := galRestrict' A B C
  invFun := galLift K L E
  left_inv := fun φ => galLift_galRestrict' K L E φ
  right_inv := fun φ => galRestrict'_galLift K L E φ

variable [Algebra L E] [IsScalarTower K L E] [Normal K E]

theorem embedding_representative (φ : B →ₐ[A] C) :
    ∃ g : C ≃ₐ[A] C, g.toAlgHom.comp
      (galRestrict' A B C (IsScalarTower.toAlgHom K L E)) = φ := by
  let f := galLift K L E φ
  let u := AlgEquiv.ofBijective (f.liftNormal E)
    (AlgHom.normal_bijective K E E _)
  have hu : u.toAlgHom.comp (IsScalarTower.toAlgHom K L E) = f := by
    ext x
    exact f.liftNormal_commutes E x
  refine ⟨galRestrict A K E C u, ?_⟩
  have h := galRestrict'_comp A B C C (IsScalarTower.toAlgHom K L E) u.toAlgHom
  rw [hu] at h
  change (galRestrict' A C C u.toAlgHom).comp _ = _
  rw [←h]
  exact (restrictEquiv K L E (A:=A) (B:=B) (C:=C)).apply_symm_apply φ

include K L E in
theorem embedding_transitive :
    letI := postAction A B C
    MulAction.IsPretransitive (C ≃ₐ[A] C) (B →ₐ[A] C) := by
  let := postAction A B C
  constructor
  intro x y
  obtain ⟨g,rfl⟩ := embedding_representative K L E x
  obtain ⟨h,rfl⟩ := embedding_representative K L E y
  let u := galRestrict' A B C (IsScalarTower.toAlgHom K L E)
  exact ⟨h * g⁻¹,show (h * g⁻¹) • g • u = h • u by rw [mul_smul,inv_smul_smul]⟩

end
#print axioms pull_post
#print axioms embedding_representative
#print axioms embedding_transitive
end
end MultiplicationBudget.BReflection.GeometricMass
