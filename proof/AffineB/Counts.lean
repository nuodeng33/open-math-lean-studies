module

public import AffineB.Fiber

/-! Point counts for the actual 31-coordinate polynomial map with the two distinct positions retained. -/
@[expose] public section
namespace MultiplicationBudget.AffineB
open Polynomial OrderedB
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 1800000

structure Geometric (y : Labels ℂ) : Prop where
  guarded : Clear y
  finite : Finite (Fiber y)
  count : Nat.card (Fiber y) = N

theorem geometric :
    ∃ p : MP 31, p ≠ 0 ∧ ∀ y : Labels ℂ, MvPolynomial.aeval y p ≠ 0 → Geometric y := by
  obtain ⟨q,hq,hφ⟩ := clear_open
  obtain ⟨r,hr,hψ⟩ := NormalB.centered_degree
  refine ⟨q*r,mul_ne_zero hq hr,fun y hy => ?_⟩
  rw [map_mul] at hy
  have g := hφ y (left_ne_zero_of_mul hy)
  have d := hψ y (right_ne_zero_of_mul hy)
  let := d.finite
  exact ⟨g,Finite.of_equiv _ (matchFiber g),
    (Nat.card_congr (matchFiber g).symm).trans d.exact_count⟩

theorem real_parity :
    ∃ p : MP 31, p ≠ 0 ∧ ∀ y : Labels ℝ, MvPolynomial.aeval y p ≠ 0 →
      Clear y ∧ Finite (Fiber y) ∧ Nat.card (Fiber y) % 2 = N % 2 := by
  obtain ⟨q,hq,hφ⟩ := clear_open
  obtain ⟨r,hr,hψ⟩ := NormalB.centered_real
  refine ⟨q*r,mul_ne_zero hq hr,fun y hy => ?_⟩
  rw [map_mul] at hy
  have g := hφ y (left_ne_zero_of_mul hy)
  obtain ⟨hf,he,_⟩ := hψ y (right_ne_zero_of_mul hy)
  exact ⟨g,Finite.of_equiv _ (matchFiber g),by rwa [Nat.card_congr (matchFiber g).symm]⟩

theorem independent {y : Labels ℂ} (hy : AlgebraicIndependent ℚ y) : Geometric y := by
  obtain ⟨p,hp,h⟩ := geometric
  exact h y fun e => hp (algebraicIndependent_iff.mp hy p e)

theorem dominant : AlgebraicIndependent ℚ φ := by
  obtain ⟨y,hy⟩ := (@independent_dense 31).nonempty
  have hi : AlgebraicIndependent ℚ (Complex.ofRealHom ∘ y) :=
    AlgebraicIndependent.map hy (f := IsScalarTower.toAlgHom ℚ ℝ ℂ) (by
      exact Complex.ofReal_injective.injOn)
  have g := independent hi
  have hp : 0 < Nat.card (Fiber (Complex.ofRealHom ∘ y)) := g.count.symm ▸ degree_positive
  obtain ⟨w,e⟩ := Classical.choice (Nat.card_pos_iff.mp hp).1
  apply AlgebraicIndependent.of_comp (MvPolynomial.aeval w)
  change AlgebraicIndependent ℚ (substitute φ w)
  rwa [φ_eval,e,values_target]

end
end MultiplicationBudget.AffineB
