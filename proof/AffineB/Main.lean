module

public import AffineB.Embeddings
public import AffineB.Counts
public import AffineB.Centered

/-! The degree of the full affine map, measured in characteristic-zero function fields, is exactly the unquotiented ordered degree. -/
@[expose] public section
namespace MultiplicationBudget.AffineB
open Polynomial OrderedB
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 1800000

variable {E : Type} [Field E] [CharZero E] {y : Labels E}

def asSquare (y : Labels E) : Fiber y ≃ Square.Fiber φ y :=
  Equiv.subtypeEquivRight (fun w => by rw [φ_eval,output_iff])

theorem exact_degree : Square.degree φ = N := by
  obtain ⟨y,hy⟩ := (@independent_dense 31).nonempty
  have hi : AlgebraicIndependent ℚ (Complex.ofRealHom ∘ y) :=
    AlgebraicIndependent.map hy (f := ReflectionB.incl) ReflectionB.incl.injective.injOn
  exact (Square.geometric φ dominant hi).2.symm.trans
    ((Nat.card_congr (asSquare _).symm).trans (independent hi).count)

theorem independent_clear (hy : AlgebraicIndependent ℚ y) : Clear y := by
  obtain ⟨p,hp,hq⟩ := clear_open
  exact hq y fun e => hp (algebraicIndependent_iff.mp hy p e)

theorem generic_fibers [IsAlgClosed E] (hy : AlgebraicIndependent ℚ y) :
    Finite (Fiber y) ∧ Nat.card (Fiber y) = N ∧
    Finite (rawFiber (NormalB.target y)) ∧ Nat.card (rawFiber (NormalB.target y)) = N ∧
    Finite (reducedFiber (NormalB.target y)) ∧
      Nat.card (reducedFiber (NormalB.target y)) = N := by
  obtain ⟨h₁,h₂⟩ := Square.geometric φ dominant hy
  have h := independent_clear hy
  have n := (Nat.card_congr (asSquare y)).trans (h₂.trans exact_degree)
  have hf := Finite.of_equiv _ (asSquare y).symm
  exact ⟨hf,n,Finite.of_equiv _ (matchFiber h).symm,(Nat.card_congr (matchFiber h)).trans n,
    Finite.of_equiv _ (reduced h).symm,(Nat.card_congr (reduced h)).trans n⟩

theorem input_independent (hy : AlgebraicIndependent ℚ y) (x : Fiber y) :
    AlgebraicIndependent ℚ x.val :=
  Square.preimage_independent φ hy ((asSquare y) x).property

lemma generic_pivot : h (Square.gens 31) ≠ 0 := by
  have hi : AlgebraicIndependent ℚ (Square.gens 31) := by
    have hu := IsFractionRing.injective (MP 31) (Square.L 31)
    exact (IsTranscendenceBasis.mvPolynomial (Fin 31) ℚ).1.map
      (f := IsScalarTower.toAlgHom ℚ (MP 31) (Square.L 31)) hu.injOn
  rw [← h_eval]
  exact fun e => h_nonzero (algebraicIndependent_iff.mp hi _ e)

end
end MultiplicationBudget.AffineB
