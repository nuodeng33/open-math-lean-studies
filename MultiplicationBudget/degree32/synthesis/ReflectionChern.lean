import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring

namespace MF25.ReflectionChern

/-- The first six coefficients of the quotient, certified by exact division
of the error by x^6. This identity requires no inverse for the denominator. -/
theorem chern_expansion {R : Type*} [CommRing R] (x : R) :
    let P := (1 + 6*x) * (1 + 7*x) * (1 + 8*x) * (1 + 10*x) *
      (1 + 11*x) * (1 + 12*x) * (1 + 13*x) * (1 + 14*x)
    let Q := (1 + x)^2 * (1 + 3*x) * (1 + 5*x)
    x^6 ∣ Q * (1 + 71*x + 2099*x^2 + 33031*x^3 + 290103*x^4 + 1312155*x^5) - P := by
  dsimp
  refine ⟨-1921635 - 15678765*x - 26507205*x^2 + 19682325*x^3, ?_⟩
  ring

theorem odd_top_coefficient : Odd (1312155 : ℕ) := ⟨656077, rfl⟩

/-- A fixed-point-free involution would pair the factors in the product of
one minus sign per point, forcing this product to equal one. -/
theorem odd_fiber_fixed_point {S : Type*} [Fintype S] (σ : S → S)
    (hσ : Function.Involutive σ) (h : Odd (Fintype.card S)) : ∃ s, σ s = s := by
  by_contra hn
  have hp : (∏ _s : S, (-1 : ℤ)) = 1 :=
    Finset.prod_ninvolution σ (fun _ => by simp) (fun s _ hs => hn ⟨s, hs⟩)
      (fun _ => Finset.mem_univ _) hσ
  rw [Finset.prod_const, Finset.card_univ, h.neg_one_pow] at hp
  exact (by decide : (-1 : ℤ) ≠ 1) hp

#print axioms chern_expansion
#print axioms odd_top_coefficient
#print axioms odd_fiber_fixed_point

end MF25.ReflectionChern
