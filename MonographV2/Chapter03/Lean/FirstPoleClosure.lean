import FirstPoleCount
import FirstPoleEmbeddings
import Mathlib.RingTheory.DedekindDomain.IntegralClosure

/-! A local weight is a geometric count in any finite Galois overfield.
There is no Galois assumption on L/K. The extension E is used to
realize the embeddings, never to replace the weights of L. -/
namespace MultiplicationBudget.BReflection.GeometricMass
open Ideal
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 28000

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [IsDomain A] [IsPrincipalIdealRing A] [IsDomain B] [IsDomain C]
    [Algebra A B] [Algebra A C]
    (K L E : Type) [Field K] [Field L] [Field E]
    [Algebra A K] [IsFractionRing A K]
    [Algebra K L] [Algebra A L] [IsScalarTower A K L]
    [Algebra K E] [Algebra A E] [IsScalarTower A K E]
    [Algebra B L] [IsScalarTower A B L] [IsIntegralClosure B A L]
    [Algebra C E] [IsScalarTower A C E] [IsIntegralClosure C A E]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [FiniteDimensional K E] [IsGalois K E]
    [Algebra L E] [IsScalarTower K L E]
    (p : Ideal A) [p.IsPrime] [Fintype (p.primesOver B)]

/-- Each conjugate is assigned the middle prime by pulling back one
fixed prime in the normal extension. This formula allows any selection
of the actual places, including a union of several ramification types. -/
theorem sum_conjugates (P₀ : p.primesOver C) (w : p.primesOver B → ℕ) :
    (∑ σ : L →ₐ[K] E, w (pull p (galRestrict' A B C σ) P₀)) =
      ∑ q : p.primesOver B, w q * (q.val.ramificationIdx A * q.val.inertiaDeg A) := by
  classical
  let φ : B →ₐ[A] C := galRestrict' A B C (IsScalarTower.toAlgHom K L E)
  let : Algebra B C := φ.toRingHom.toAlgebra
  have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  have hφ : Function.Injective (algebraMap B C) := by
    intro x y h
    have h' := congrArg (algebraMap C E) (show φ x = φ y from h)
    unfold φ at h'
    rw [algebraMap_galRestrict'_apply, algebraMap_galRestrict'_apply] at h'
    exact IsIntegralClosure.algebraMap_injective B A L
      ((IsScalarTower.toAlgHom K L E).injective h')
  have : Module.IsTorsionFree A L := .trans_faithfulSMul A K L
  have : Module.IsTorsionFree A E := .trans_faithfulSMul A K E
  have : IsDedekindDomain B := IsIntegralClosure.isDedekindDomain A K L B
  have : Module.Finite A C := IsIntegralClosure.finite A K E C
  have : Module.Free A C := IsIntegralClosure.module_free A K E C
  have : Module.IsTorsionFree B C := Module.isTorsionFree_iff_algebraMap_injective.mpr hφ
  have : Module.Finite B C := Module.Finite.of_restrictScalars_finite A B C
  have : Algebra.IsIntegral A B := ⟨IsIntegralClosure.isIntegral A L⟩
  have : IsFractionRing C E := IsIntegralClosure.isFractionRing_of_finite_extension A K E C
  let : Fintype (p.primesOver C) := (Algebra.QuasiFinite.finite_primesOver (S:=C) p).fintype
  let : ∀ q : p.primesOver B, Fintype (q.val.primesOver C) :=
    fun q => (Algebra.QuasiFinite.finite_primesOver (S:=C) q.val).fintype
  let e := restrictEquiv K L E (A:=A) (B:=B) (C:=C)
  let : Fintype (B →ₐ[A] C) := Fintype.ofEquiv _ e
  have : Finite (C ≃ₐ[A] C) := Finite.of_surjective _ (galRestrict A K E C).surjective
  have : IsGaloisGroup (C ≃ₐ[A] C) A C :=
    ⟨inferInstance, inferInstance, Algebra.isInvariant_of_isGalois' A K E C⟩
  let := postAction A B C
  have : MulAction.IsPretransitive (C ≃ₐ[A] C) (B →ₐ[A] C) :=
    embedding_transitive (A:=A) (B:=B) (C:=C) K L E
  have card : Fintype.card (B →ₐ[A] C) = Module.finrank A B := by
    rw [← Fintype.card_congr e, IsIntegralClosure.rank A K L B]
    apply AlgHom.card_of_splits
    intro x
    rw [← minpoly.algebraMap_eq (algebraMap L E).injective x]
    exact Normal.splits (inferInstance : Normal K E) _
  let v := fun f : B →ₐ[A] C => fun P => w (pull p f P)
  calc
    _ = ∑ f : B →ₐ[A] C, v f P₀ := Equiv.sum_comp e (fun f => v f P₀)
    _ = _ := geometric_count p (C ≃ₐ[A] C) φ P₀ card w v (fun _ => rfl)
      (fun g f P => congrArg w (pull_post p f P g))

theorem count_places (P₀ : p.primesOver C) (W : p.primesOver B → Prop)
    [DecidablePred W] :
    Nat.card {σ : L →ₐ[K] E // W (pull p (galRestrict' A B C σ) P₀)} =
      ∑ q ∈ Finset.univ.filter W, q.val.ramificationIdx A * q.val.inertiaDeg A := by
  classical
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter,Finset.sum_filter]
  simpa only [ite_mul,one_mul,zero_mul] using
    sum_conjugates K L E p P₀ (fun q => if W q then 1 else 0)

#print axioms count_places
#print axioms sum_conjugates
end
end MultiplicationBudget.BReflection.GeometricMass
