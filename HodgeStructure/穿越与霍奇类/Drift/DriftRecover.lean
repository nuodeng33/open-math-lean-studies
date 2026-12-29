import DriftPrime
noncomputable section
namespace MovingPole
open PowerSeries
open scoped Polynomial

variable {R A B : Type*} [CommRing R] [IsDomain R] [CommRing A] [CommRing B]
variable [IsLocalRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
variable {t : R} {n k d : ℕ} {p q : A⟦X⟧}

theorem compress (hp : Prime t) (φ : R →+* A) (hs : Function.Surjective φ)
    (hz : ∀ x, φ x = 0 ↔ t^n ∣ x)
    (π : A →+* B) (he : ∀ x, t^(k+1) ∣ x → π (φ x) = 0)
    (hg : q.map (IsLocalRing.residue A) ≠ 0) (hm : Relation d p q)
    (hk : k*(central q * (d-1) + 1) < n) :
    q.map π ∣ p.map π := by
  obtain ⟨a,r,hr,hn⟩ := powerRemainder hg hm
  have h := recoverPolynomial hp φ hs hz π he hn hk
  refine ⟨a.map π,?_⟩
  rw [hr.eq_mul_add,map_add,map_mul,← Polynomial.polynomial_map_coe,h]
  simp

end MovingPole
