module

public import PencilTwist.Labels
public import PencilTwist.Place

@[expose] public section

/-! Specialization at infinity at a chosen independent label. All
the other labels remain independent with odd residual degree. -/
namespace MultiplicationBudget.PencilTwist
open MF25.BGenericSquare Polynomial
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 22000

variable {I E : Type} [Field E] [CharZero E]

theorem descent {y : I → E} (hy : AlgebraicIndependent ℚ y)
    (ho : Odd (Module.finrank ↥(generated y) E)) (j : I)
    (contra : ∀ (T : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T]
        [Algebra T E] [IsFractionRing T E] [CharZero (IsLocalRing.ResidueField T)]
        (t : Away j → T),
      (∀ i, algebraMap T E (t i) = y i.val) →
      OddPole T (y j) →
      AlgebraicIndependent ℚ (IsLocalRing.residue T ∘ t) →
      Odd (Module.finrank ↥(generated (IsLocalRing.residue T ∘ t)) (IsLocalRing.ResidueField T)) →
      False) : False := by
  let x := away y j
  let F := ↥(generated x)
  let A := Polynomial F
  let M := FractionRing A
  let ev : A →ₐ[F] E := Polynomial.aeval ((y j)⁻¹)
  have hi : Function.Injective ev := transcendental_iff_injective.mp (away_transcendental hy j)
  let : Algebra A E := ev.toRingHom.toAlgebra
  let σ : M →+* E := IsFractionRing.lift hi
  let : Algebra M E := σ.toAlgebra
  let : IsScalarTower A M E := IsScalarTower.of_algebraMap_eq fun a =>
    (IsFractionRing.lift_algebraMap hi a).symm
  let φ := asRational σ
  have hs : generated y ≤ φ.fieldRange := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    by_cases e : i = j
    · subst i
      have h : (y j)⁻¹ ∈ φ.fieldRange := by
        refine ⟨algebraMap A M X,?_⟩
        exact (IsFractionRing.lift_algebraMap hi X).trans (Polynomial.aeval_X _)
      have hi₁ := φ.fieldRange.inv_mem h
      rw [inv_inv] at hi₁
      exact hi₁
    · let z : F := inside x ⟨i,e⟩
      refine ⟨algebraMap A M (C z),?_⟩
      exact (IsFractionRing.lift_algebraMap hi (C z)).trans (Polynomial.aeval_C _ _)
  obtain ⟨k,hk⟩ := IntermediateField.finrank_dvd_of_le_left hs
  rw [hk] at ho
  have hok : Odd (Module.finrank M E) := by
    rw [range_rank]
    exact (Nat.odd_mul.mp ho).1
  let : FiniteDimensional M E := FiniteDimensional.of_finrank_pos (by
    obtain ⟨r,hr⟩ := hok
    omega)
  refine odd_place (F:=F) (y j) (hy.ne_zero j) (Polynomial.aeval_X _) hok ?_
  intro T _ _ _ _ _ b hb hp hr
  let f := (IsLocalRing.residue T).comp b
  let : CharZero (IsLocalRing.ResidueField T) := by
    let : Algebra ℚ (IsLocalRing.ResidueField T) := (f.comp (algebraMap ℚ F)).toAlgebra
    exact charZero_of_injective_algebraMap (algebraMap ℚ (IsLocalRing.ResidueField T)).injective
  obtain ⟨h₁,h₂⟩ := transport (away_independent hy j) f hr
  refine contra T (b ∘ inside x) (fun i => ?_) hp h₁ h₂
  exact (hb (inside x i)).trans (Polynomial.aeval_C _ _)

#print axioms descent
end
end MultiplicationBudget.PencilTwist
