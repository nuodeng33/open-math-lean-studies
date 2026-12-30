import KSFinalSlDimension

namespace KSFinal
namespace SupportLimit

open Finset

open MvPolynomial Algebra Cardinal

variable {d e : ℕ} {I : Type} [Fintype I] {k : Type} [Field k]

/-- A finite chart of independent coordinate equations chooses one set
of radii before any specialization ring or component is inspected. -/
theorem chart (S : (Fin (e+1) → I) → Finset (Exponent d))
    (ne : ∀ i, (S i).Nonempty)
    (P : (Fin (e+1) → I) → Exponent d → MvPolynomial (Fin (e+1)) k)
    (nz : ∀ i p, p ∈ S i → P i p ≠ 0) :
    ∃ B : ℕ, 1 < B ∧
      (∀ j : Fin d, 0 < B^j.val ∧ B^j.val < B^d) ∧
      (∑ j : Fin d, B^j.val) < B^d ∧
      ∀ (R K : Type) [CommRing R] [Field K] [Algebra k K]
        (x : I → K) [Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) K]
        (s : R) (f : R →+* K) (z : Fin d → R)
        (q : (Fin (e+1) → I) → Exponent d → R),
        (∀ a, s*a=0 → a=0) → f s = 0 → (∀ j, IsUnit (f (z j))) →
        (∀ i p, p ∈ S i → f (q i p) = aeval (x ∘ i) (P i p)) →
        (∀ i, (∑ y ∈ S i, (s^(B^d))^y.1 *
           (∏ j : Fin d, ((s^(B^j.val))*z j)^(y.2 j)) * q i y) = 0) →
        Algebra.trdeg k K ≤ (e : Cardinal) := by
  obtain ⟨B,h,r,t,m⟩ := torus S ne
  refine ⟨B,h,r,t,?_⟩
  intro R K _ _ _ x _ s f z q reg zero un ev eq
  refine dimension x e ?_
  intro i
  obtain ⟨a,ha,l⟩ := m i
  exact ⟨P i a,nz _ _ ha,
    (ev i a ha).symm.trans (l R K s f z (q i) reg zero un (eq i))⟩

end SupportLimit
end KSFinal
