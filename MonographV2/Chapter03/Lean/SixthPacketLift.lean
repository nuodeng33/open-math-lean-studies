import SixthPacketLength
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.AdicCompletion.Functoriality

namespace MF25.ReflectionSixthPacket
open scoped Pointwise
set_option maxHeartbeats 850000
set_option maxRecDepth 18000

variable {K A S R : Type} [Field K] [CommRing A] [Algebra K A]
variable [CommRing S] [Algebra K S] [Algebra A S] [IsScalarTower K A S]
variable [CommRing R] [Algebra K R]

/-- Four generators after specialization lift to four generators of the
family. Completeness is needed on the coefficient module, and separation
on the target. Finite generation of the latter is not assumed. -/
theorem lift_four (I : Ideal A) [IsPrecomplete I (Fin 4 → A)] [IsHausdorff I S]
    (q : S →ₐ[K] R) (hq : ∀ s, q s=0 → s ∈ I • (⊤ : Submodule A S))
    (v : Fin 4 → S) (hv : Submodule.span K (Set.range (q ∘ v))=⊤) :
    Submodule.span A (Set.range v)=⊤ := by
  have hs : Function.Surjective (Fintype.linearCombination K (q ∘ v)) :=
    LinearMap.range_eq_top.mp (by rw [Fintype.range_linearCombination,hv])
  rw [←Fintype.range_linearCombination,LinearMap.range_eq_top]
  apply surjective_of_mkQ_comp_surjective (I:=I)
  intro y
  obtain ⟨s,rfl⟩ := (I • (⊤ : Submodule A S)).mkQ_surjective y
  obtain ⟨b,hb⟩ := hs (q s)
  refine ⟨algebraMap K A ∘ b,?_⟩
  rw [LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.mkQ_apply]
  apply (Submodule.Quotient.eq _).mpr
  apply hq
  rw [map_sub,sub_eq_zero,←hb]
  simp only [Fintype.linearCombination_apply,Function.comp_apply,
    IsScalarTower.algebraMap_smul,map_sum,map_smul]

variable [Algebra ℚ R]
theorem packet_four_generators (I : Ideal A)
    [IsPrecomplete I (Fin 4 → A)] [IsHausdorff I S]
    (q : S →ₐ[K] R) (hs : Function.Surjective q)
    (hq : ∀ s, q s=0 → s ∈ I • (⊤ : Submodule A S))
    (m : Ideal R) (e w : R) (hspan : m=Ideal.span {e,w}) (hjac : m ≤ Ring.jacobson R)
    (hp : pForm e w ∈ m^3) (hr : qForm e w ∈ m^3)
    (res : ∀ x : R, ∃ a : K, x-algebraMap K R a ∈ m) :
    ∃ v : Fin 4 → S, Submodule.span A (Set.range v)=⊤ := by
  let l : Fin 4 → R := ![1,e,w,w^2]
  choose v hv using fun i => hs (l i)
  refine ⟨v,lift_four I q hq v ?_⟩
  rw [show q ∘ v=l from funext hv]
  exact (packet_length_bound K m e w hspan hjac hp hr res).1

#print axioms lift_four
#print axioms packet_four_generators
end MF25.ReflectionSixthPacket
