import SixthPacketLift
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.TensorProduct.Basic

/-! Exhaustion of the geometric generic fiber after base change. -/
namespace MF25.ReflectionSixthPacket
open scoped TensorProduct Pointwise
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000

variable {K A S R L : Type} [Field K] [CommRing A] [Algebra K A]
variable [CommRing S] [Algebra K S] [Algebra A S] [IsScalarTower K A S]
variable [CommRing R] [Algebra K R] [Algebra ℚ R] [Field L] [Algebra A L]

theorem packet_base_change (I : Ideal A) [IsPrecomplete I (Fin 4 → A)] [IsHausdorff I S]
    (q : S →ₐ[K] R) (hs : Function.Surjective q)
    (hq : ∀ s, q s=0 → s ∈ I • (⊤ : Submodule A S))
    (m : Ideal R) (e w : R) (hspan : m=Ideal.span {e,w}) (hjac : m ≤ Ring.jacobson R)
    (hp : pForm e w ∈ m^3) (hr : qForm e w ∈ m^3)
    (res : ∀ x : R, ∃ a : K, x-algebraMap K R a ∈ m) :
    Module.Finite L (L ⊗[A] S) ∧ Module.finrank L (L ⊗[A] S) ≤ 4 := by
  obtain ⟨v,hv⟩ := packet_four_generators I q hs hq m e w hspan hjac hp hr res
  let g := TensorProduct.mk A L S 1
  have h : Submodule.span L (Set.range (g ∘ v))=⊤ := by
    rw [Set.range_comp]
    change Submodule.span L (TensorProduct.mk A L S 1 '' Set.range v)=⊤
    rw [←Submodule.baseChange_span,hv,Submodule.baseChange_top]
  have hsurj : Function.Surjective (Fintype.linearCombination L (g ∘ v)) :=
    LinearMap.range_eq_top.mp (by rw [Fintype.range_linearCombination,h])
  exact ⟨Module.Finite.of_surjective _ hsurj,by simpa using finrank_le_of_span_eq_top h⟩

/-- Four distinct lifts already reach the entire length bound.
This uses the actual algebra of the chosen fiber, including nilpotents. -/
theorem packet_exhaustion {F B Ω : Type} [Field F] [CommRing B] [Algebra F B]
    [Field Ω] [Algebra F Ω] [Module.Finite F B]
    (hd : Module.finrank F B ≤ 4)
    (f : Fin 4 → (B →ₐ[F] Ω)) (hf : Function.Injective f) :
    Module.finrank F B = 4 ∧ Function.Bijective f := by
  have hlo := Nat.card_le_card_of_injective f hf
  have hhi := card_algHom_le_finrank F B Ω
  rw [Nat.card_fin] at hlo
  refine ⟨by omega,(Nat.bijective_iff_injective_and_card f).mpr ⟨hf,?_⟩⟩
  rw [Nat.card_fin]
  omega

#print axioms packet_base_change
#print axioms packet_exhaustion
end
end MF25.ReflectionSixthPacket
