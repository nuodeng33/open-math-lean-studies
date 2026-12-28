module

public import BGenericSquare.Geometry
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

@[expose] public section

/-! Rational labels, transport to the coefficient field, and the one
omitted transcendental coordinate. -/
namespace MultiplicationBudget.PencilTwist
open MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 170000
set_option maxRecDepth 20000

variable {I E D : Type} [Field E] [CharZero E] [Field D] [CharZero D]

def generated (x : I → E) := IntermediateField.adjoin ℚ (Set.range x)
def inside (x : I → E) (i : I) : generated x :=
  ⟨x i, IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)⟩

theorem inside_independent {x : I → E} (hx : AlgebraicIndependent ℚ x) :
    AlgebraicIndependent ℚ (inside x) := by
  apply AlgebraicIndependent.of_comp (generated x).val
  exact hx

theorem inside_top (x : I → E) :
    IntermediateField.adjoin ℚ (Set.range (inside x)) = ⊤ := by
  refine IntermediateField.lift_injective (generated x) ?_
  rw [IntermediateField.lift_adjoin,IntermediateField.lift_top,←Set.range_comp]
  rfl

theorem range_rank {F : Type} [Field F] [Algebra ℚ F] [Algebra F D] :
    Module.finrank F D = Module.finrank ↥(asRational (algebraMap F D)).fieldRange D := by
  let b := asRational (algebraMap F D)
  exact Algebra.finrank_eq_of_equiv_equiv (AlgEquiv.ofInjectiveField b).toRingEquiv
    (RingEquiv.refl D) rfl

theorem transport {x : I → E} (hx : AlgebraicIndependent ℚ x) (b : generated x →+* D)
    (ho : letI := b.toAlgebra
          Odd (Module.finrank ↥(generated x) D)) :
    AlgebraicIndependent ℚ (b ∘ inside x) ∧
    Odd (Module.finrank ↥(generated (b ∘ inside x)) D) := by
  let := b.toAlgebra
  let φ := asRational b
  refine ⟨(inside_independent hx).map' (f:=φ) b.injective,?_⟩
  have he : generated (b ∘ inside x) = φ.fieldRange := by
    rw [AlgHom.fieldRange_eq_map,← inside_top x,IntermediateField.adjoin_map,←Set.range_comp]
    rfl
  rw [he]
  exact (range_rank (D:=D) (F:=↥(generated x))) ▸ ho

abbrev Away (j : I) := {i : I // i ≠ j}
def away (x : I → E) (j : I) (i : Away j) := x i.val

theorem away_independent {x : I → E} (hx : AlgebraicIndependent ℚ x) (j : I) :
    AlgebraicIndependent ℚ (away x j) := hx.comp Subtype.val Subtype.val_injective

theorem away_transcendental {x : I → E} (hx : AlgebraicIndependent ℚ x) (j : I) :
    Transcendental ↥(generated (away x j)) (x j)⁻¹ := by
  have hr : Set.range (away x j) = x '' {i | i ≠ j} := by
    ext u
    constructor
    · rintro ⟨⟨i,hi⟩,rfl⟩
      exact ⟨i,hi,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,hi⟩,rfl⟩
  have h : Transcendental ↥(generated (away x j)) (x j) := by
    rw [generated,hr,IntermediateField.transcendental_adjoin_iff]
    exact hx.transcendental_adjoin (s:={i | i ≠ j}) (by simp)
  exact fun e => h (IsAlgebraic.inv_iff.mp e)

#print axioms transport
#print axioms away_transcendental
end
end MultiplicationBudget.PencilTwist
