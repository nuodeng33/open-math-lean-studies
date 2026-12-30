import KSFinalSlSym

namespace KSFinal
namespace SupportLimit

open Finset

open MvPolynomial Algebra Cardinal

variable {d e : ℕ} {I G : Type} [Fintype I] [Fintype G] {k : Type} [Field k]

/-- The function field L of the special component may contain
arbitrary extra independent torus coordinates. Only its projected
subfield K has to be algebraic over the finitely many x coordinates.
G indexes affine charts; a single B works for all of them. -/
theorem projection (S : G × (Fin (e+1) → I) → Finset (Exponent d))
    (ne : ∀ i, (S i).Nonempty)
    (P : G × (Fin (e+1) → I) → Exponent d → MvPolynomial (Fin (e+1)) k)
    (nz : ∀ i p, p ∈ S i → P i p ≠ 0) :
    ∃ B : ℕ, 1 < B ∧
      (∀ j : Fin d, 0 < B^j.val ∧ B^j.val < B^d) ∧
      (∑ j : Fin d, B^j.val) < B^d ∧
      ∀ (g : G) (R K L : Type) [CommRing R] [Field K] [Algebra k K] [Field L]
        (embed : K →+* L) (x : I → K)
        [Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) K]
        (s : R) (f : R →+* L) (z : Fin d → R)
        (q : (Fin (e+1) → I) → Exponent d → R),
        (∀ a, s*a=0 → a=0) → f s = 0 → (∀ j, IsUnit (f (z j))) →
        (∀ i p, p ∈ S (g,i) → f (q i p) = embed (aeval (x ∘ i) (P (g,i) p))) →
        (∀ i, (∑ y ∈ S (g,i), (s^(B^d))^y.1 *
           (∏ j : Fin d, ((s^(B^j.val))*z j)^(y.2 j)) * q i y) = 0) →
        Algebra.trdeg k K ≤ (e : Cardinal) := by
  obtain ⟨B,h,r,t,m⟩ := torus S ne
  refine ⟨B,h,r,t,?_⟩
  intro g R K L _ _ _ _ embed x _ s f z q reg zero un ev eq
  refine dimension x e ?_
  intro i
  obtain ⟨a,ha,l⟩ := m (g,i)
  refine ⟨P (g,i) a,nz _ _ ha,embed.injective ?_⟩
  rw [map_zero,← ev i a ha]
  exact l R L s f z (q i) reg zero un (eq i)

end SupportLimit
end KSFinal
