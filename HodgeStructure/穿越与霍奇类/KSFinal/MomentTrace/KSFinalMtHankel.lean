import KSFinalMtRows

namespace KSFinal
namespace MomentTrace



open RamifiedJet MvPolynomial

variable {K B σ : Type*} [Field K] {n j : ℕ}
variable [CommRing B] [Algebra K B] [Algebra (Jet K j) B] [IsScalarTower K (Jet K j) B]
variable [FiniteDimensional K B]

/-- Arbitrary monomial minors on the high truncated ring force an
explicit vector-space length bound on every nondegenerate low pairing
quotient. No compatibility with orders above n is assumed. -/
theorem truncated_hankel (hle : j ≤ n) (r : ℕ) (hd : j * (r+1) ≤ n)
    (L : MvPolynomial σ (Jet K n) →ₗ[Jet K n] Jet K n)
    (ℓ : B →ₗ[Jet K j] Jet K j)
    (hℓ : ∀ y, (∀ x, ℓ (x * y) = 0) → y = 0)
    (p : MvPolynomial σ (Jet K n) → B) (hp : Function.Surjective p)
    (hL : ∀ u v, shorter K hle (L (u * v)) = ℓ (p u * p v))
    (hm : ∀ f g : Fin (r+1) → (σ →₀ ℕ),
      (Matrix.of fun i l => L (monomial (f i + g l) 1)).det = 0) :
    Module.finrank K B ≤ (j+1) * r := by
  refine jet_length hle r hd ℓ hℓ p hp (fun u v => L (u*v)) hL ?_
  refine all_minors (R := Jet K n) (I := Fin (r+1)) (B := MvPolynomial σ (Jet K n))
    L (basisMonomials σ (Jet K n)) ?_
  intro f g
  simpa only [coe_basisMonomials, monomial_mul_monomial, one_mul] using hm f g

end MomentTrace
end KSFinal
