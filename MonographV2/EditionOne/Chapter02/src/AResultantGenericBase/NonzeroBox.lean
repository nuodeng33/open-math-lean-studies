module

public import Mathlib.Algebra.MvPolynomial.Funext

/-! Nonzero principal polynomials meet every box with infinite sides.
This supplies the algebraic genericity assertion, not a topology-dependent density theorem. -/
@[expose] public section
namespace MultiplicationBudget.AResultant.Generic
open MvPolynomial

variable {σ : Type*} {K : Type*} [CommRing K] [IsDomain K]

theorem nonzero_on_box (P : MvPolynomial σ K) (hP : P ≠ 0) (s : σ → Set K)
    (hs : ∀ i,(s i).Infinite) : ∃ z ∈ Set.pi Set.univ s, eval z P ≠ 0 := by
  by_contra! h
  apply hP
  apply MvPolynomial.funext_set s hs
  intro x hx
  rw [h x hx,map_zero]

theorem intersection_principal_box (P Q : MvPolynomial σ K) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (s : σ → Set K) (hs : ∀ i,(s i).Infinite) :
    ∃ z ∈ Set.pi Set.univ s, eval z P ≠ 0 ∧ eval z Q ≠ 0 := by
  obtain ⟨z,hz,hne⟩ := nonzero_on_box (P*Q) (mul_ne_zero hP hQ) s hs
  rw [map_mul,mul_ne_zero_iff] at hne
  exact ⟨z,hz,hne⟩

variable {L : Type*} [Field L] [CharZero L]

theorem rational_nonzero_on_box (P : MvPolynomial σ ℚ) (hP : P ≠ 0)
    (s : σ → Set L) (hs : ∀ i,(s i).Infinite) :
    ∃ z ∈ Set.pi Set.univ s, eval₂Hom (Rat.castHom L) z P ≠ 0 := by
  have hi : Function.Injective (MvPolynomial.map (σ:=σ) (Rat.castHom L)) :=
    MvPolynomial.map_injective _ (Rat.castHom L).injective
  have hp : MvPolynomial.map (Rat.castHom L) P ≠ 0 := by
    intro hz
    apply hP
    exact hi (by rw [hz,map_zero])
  obtain ⟨z,hz,hne⟩ := nonzero_on_box _ hp s hs
  refine ⟨z,hz,?_⟩
  rwa [coe_eval₂Hom,eval₂_eq_eval_map]

end MultiplicationBudget.AResultant.Generic
