import KSFinalSlFibers
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Data.Fintype.Card

namespace KSFinal
namespace SupportLimit

open Finset

open MvPolynomial Algebra Cardinal

variable {k K : Type} [Field k] [Field K] [Algebra k K]
  {I : Type} [Fintype I]

/-- If every choice of e+1 generators satisfies one genuine equation,
the function field of the component has transcendence degree ≤ e. -/
theorem dimension (x : I → K) (e : ℕ)
    [Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) K]
    (rel : ∀ a : Fin (e+1) → I, ∃ P : MvPolynomial (Fin (e+1)) k,
      P ≠ 0 ∧ aeval (x ∘ a) P = 0) :
    Algebra.trdeg k K ≤ (e : Cardinal) := by
  classical
  obtain ⟨T,t,h⟩ := exists_isTranscendenceBasis_subset (R := k) (Set.range x)
  let _ := ((Set.finite_range x).subset t).fintype
  have inj : ∀ y : T, ∃ i : I, x i = (y : K) := fun y => t y.property
  choose v hv using inj
  rw [← h.cardinalMk_eq_trdeg,Cardinal.mk_fintype,Nat.cast_le]
  by_contra! low
  obtain ⟨m⟩ : Nonempty (Fin (e+1) ↪ T) :=
    Function.Embedding.nonempty_of_card_le (by simpa using low)
  have eq : x ∘ (v ∘ m) = ((↑) : T → K) ∘ m := funext fun i => hv (m i)
  obtain ⟨P,nz,r⟩ := rel (v ∘ m)
  rw [eq] at r
  exact nz ((h.1.comp m m.injective).eq_zero_of_aeval_eq_zero P r)

end SupportLimit
end KSFinal
