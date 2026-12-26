module

public import ProjectiveSections.Differentials

@[expose] public section
namespace MultiplicationBudget.ProjectiveSections
open CutRanks Variations Specialization Submodule
noncomputable section

open IsLocalRing

variable {K σ : Type} [Field K] [CharZero K] {O B : ValuationSubring K}
  {S : Directions K} {H : Finset K} {z : K} {M : Submodule (baseRing O S) K}

lemma Rational.infinite (h : Rational O) (S : Directions K) :
    Infinite ((baseRing O S) ⧸ nullIdeal O S) := by
  let e : Above O S O := ⟨fun _ hx => hx.1,fun _ hx => hx⟩
  have := h.characteristic
  have char : CharZero ((baseRing O S) ⧸ nullIdeal O S) := (constants e).charZero
  exact Infinite.of_injective (Nat.cast : ℕ → (baseRing O S) ⧸ nullIdeal O S) Nat.cast_injective

def relative [CharZero (ResidueField B)] (e : Above O S B) : Directions (ResidueField B) where
  carrier := {d | ∀ r : baseRing O S, d (reduceAt e.base r) = 0}
  zero_mem' := fun _ => rfl
  add_mem' := fun ha hb r => by rw [add_apply,ha r,hb r,add_zero]
  smul_mem' := fun c _ hd r => by rw [smul_apply,hd r,smul_zero]

lemma flexible (e : Above O S B) [CharZero (ResidueField B)]
    {y : σ → ResidueField B} (h : Independent e y) (w : σ → ResidueField B) :
    ∃ d ∈ relative e, ∀ i, d (y i) = w i := by
  have := maximal O S
  let := Ideal.Quotient.field (nullIdeal O S)
  let := (constants e).toAlgebra
  have char : CharZero ((baseRing O S) ⧸ nullIdeal O S) := (constants e).charZero
  obtain ⟨d,fixes,hits⟩ := prescribe_over
    (show AlgebraicIndependent ((baseRing O S) ⧸ nullIdeal O S) y from h) w
  exact ⟨d,fun a => fixes (Ideal.Quotient.mk (nullIdeal O S) a),hits⟩

end
end MultiplicationBudget.ProjectiveSections
