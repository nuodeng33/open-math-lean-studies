import FirstRank.Transport
import PrimeSignField
namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.AffineB MultiplicationBudget.OrderedB MultiplicationBudget.StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option linter.style.haveILetI false
variable {C0:Type} [CommRing C0] [IsDedekindDomain C0] [Algebra PencilBase C0]
variable (q:Ideal C0) [q.IsPrime]
local notation "T" => Localization.AtPrime q
local notation "E" => IsLocalRing.ResidueField T

/-- Transport of the actual first rank from an integral local ring, with its
actual field map and genuine local involution. -/
theorem first_rank_localized (hq:q≠⊥) (i:T→+*PencilSource) (hi:Function.Injective i)
    (hb:i.comp (algebraMap PencilBase T)=baseEmbedding familyOne familyOne_injective)
    (g:T≃+*T) (hg:∀ x,i (g x)=fractionSign P31 (i x))
    (hr:∀ x,IsLocalRing.residue T (g x)=IsLocalRing.residue T x)
    (hfinite:∀ j:Fin 31,∃ a:T,i a=scale src₁ trueParam trueNormalized j) :
    ∀ j:Fin 31,∃ a:T,i a=trueNormalized j := by
  letI : IsDiscreteValuationRing T := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain C0 hq T
  let b : PencilBase→+*T:=algebraMap PencilBase T
  letI : Algebra ℚ T:=(b.comp (algebraMap ℚ PencilBase)).toAlgebra
  let : CharZero E := by
    let : Algebra ℚ E:=((IsLocalRing.residue T).comp (algebraMap ℚ T)).toAlgebra
    exact charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  let ia:T→ₐ[ℚ]PencilSource:={i with commutes':=fun r=>DFunLike.congr_fun (Subsingleton.elim
      (i.comp (algebraMap ℚ T)) (algebraMap ℚ PencilSource)) r}
  let Q:=IsLocalRing.residue T
  obtain ⟨π,hπ⟩:=IsDiscreteValuationRing.exists_irreducible T
  have hqπ:Q π=0:=(IsLocalRing.residue_eq_zero_iff _).2 hπ.not_isUnit
  let z : Labels T:=fun j=>Classical.choose (hfinite j)
  have hz : ∀ j,ia (z j)=scale src₁ trueParam trueNormalized j:=fun j=>Classical.choose_spec (hfinite j)
  obtain ⟨x,hx⟩:=first_rank_physical ia hi b hb g hg Q hr π hπ hqπ z hz
  exact fun j=>⟨x j,hx j⟩

#print axioms first_rank_localized
end
end MultiplicationBudget.BReflection.Semilinear
