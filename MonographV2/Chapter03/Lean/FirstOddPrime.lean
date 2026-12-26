import Mathlib.Algebra.Algebra.Rat
import PencilTwist.Weights
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Perfect
import Mathlib.Algebra.CharP.Algebra

/-! At the auxiliary rational prime of an odd degree number field,
take a prime with odd ramification and odd residue degree. This prime
belongs to the integral closure of the integers. It is never counted
as an extra branch of the original pencil. -/
namespace MultiplicationBudget.BReflection
open Semilinear
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 28000

variable (p : ℕ) [Fact p.Prime]

abbrev PrimeIdeal := Ideal.span {(p:ℤ)}

theorem prime_max : (PrimeIdeal p).IsMaximal := by
  rw [PrimeIdeal,←ZMod.ker_intCastRingHom]
  apply RingHom.ker_isMaximal_of_surjective
  exact ZMod.intCast_surjective

theorem prime_ne : PrimeIdeal p≠⊥ := by
  rw [PrimeIdeal,Ne,Ideal.span_singleton_eq_bot]
  exact Int.ofNat_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero

variable {E : Type} [Field E] [CharZero E] [FiniteDimensional ℚ E]

/-- The local ring and its fraction field retain the actual extension.
No prior choice of a place, or algebraic closure of its residue field,
is needed. -/
theorem odd_rational_place (ho : Odd (Module.finrank ℚ E))
    (contra : ∀ (T : Type) [CommRing T] [IsDomain T] [CharZero T]
        [IsDiscreteValuationRing T] [Algebra T E] [IsFractionRing T E]
        [Algebra (ZMod p) (IsLocalRing.ResidueField T)]
        [CharP (IsLocalRing.ResidueField T) p]
        [FiniteDimensional (ZMod p) (IsLocalRing.ResidueField T)],
      (∃ π : T, Irreducible π ∧ ∃ n : ℕ, Odd n ∧ ∃ u : Tˣ, (p:T)=↑u * π^n) →
      Odd (Module.finrank (ZMod p) (IsLocalRing.ResidueField T)) → False) : False := by
  let D := integralClosure ℤ E
  let I := PrimeIdeal p
  let : I.IsMaximal := prime_max p
  let : IsDedekindDomain D := IsIntegralClosure.isDedekindDomain ℤ ℚ E D
  obtain ⟨q,he,hf⟩ := PencilTwist.odd_prime I ho
  let : q.val.IsPrime := q.property.1
  let : q.val.LiesOver I := q.property.2
  let : q.val.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal q.val I
  have hq : q.val≠⊥ := Ideal.ne_bot_of_mem_primesOver (prime_ne p) q.property
  let T := Localization.AtPrime q.val
  let : IsDiscreteValuationRing T :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain D hq T
  let : Algebra T E := primeFieldAlg q.val
  let : IsFractionRing T E := primeFieldFraction (K:=ℚ) q.val
  let : CharZero T := ⟨by
    intro m n h
    have h' := congrArg (algebraMap T E) h
    rw [map_natCast,map_natCast] at h'
    exact Nat.cast_injective (R:=E) h'⟩
  have hp : (p:T)≠0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible T
  obtain ⟨n,u,h⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hp hπ
  have hn : q.val.ramificationIdx ℤ = n := by
    apply Ideal.IsDedekindDomain.ramificationIdx_eq_of_map_eq_pow I q.val
    change Ideal.map (algebraMap ℤ T) (Ideal.span {(p:ℤ)}) = IsLocalRing.maximalIdeal T ^ n
    rw [Ideal.map_span,Set.image_singleton,map_natCast,h,
      Ideal.span_singleton_mul_left_unit u.isUnit,←Ideal.span_singleton_pow,
      ←(IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ]
  let κ := IsLocalRing.ResidueField T
  let e : (ℤ ⧸ I) ≃+* ZMod p := Int.quotientSpanNatEquivZMod p
  let r : (D ⧸ q.val) ≃+* κ := (IsLocalization.AtPrime.equivQuotMaximalIdeal q.val T).toRingEquiv
  let φ := r.toRingHom.comp ((algebraMap (ℤ ⧸ I) (D ⧸ q.val)).comp e.symm.toRingHom)
  let : Algebra (ZMod p) κ := φ.toAlgebra
  let : CharP κ p := charP_of_injective_ringHom φ.injective p
  have hdeg : q.val.inertiaDeg ℤ = Module.finrank (ZMod p) κ := by
    rw [Ideal.inertiaDeg_eq_of_isMaximal I q.val]
    apply Algebra.finrank_eq_of_equiv_equiv e r
    apply RingHom.ext
    intro x
    change r (algebraMap (ℤ ⧸ I) (D ⧸ q.val) (e.symm (e x))) = r (algebraMap _ _ x)
    rw [e.symm_apply_apply]
  have hodd : Odd (Module.finrank (ZMod p) κ) := hdeg ▸ hf
  let : FiniteDimensional (ZMod p) κ := .of_finrank_pos hodd.pos
  exact contra T ⟨π,hπ,n,hn ▸ he,u,h⟩ hodd

#print axioms prime_max
#print axioms prime_ne
#print axioms odd_rational_place
end
end MultiplicationBudget.BReflection
