import AbelVolumeJumps

namespace AbelVolume
open Polynomial

variable {R : Type*} [CommRing R] {A : Type*} [CommMonoid A]

theorem macdonald {P : R[X]} {χ : R →+* R} {e : ℕ}
    (h : ∀ i, χ (P.coeff i) = (e.choose i : R)) :
    P.map χ = (1 + X)^e := by
  ext i
  rw [coeff_map, h, coeff_one_add_X_pow]

theorem square_zero {w : R} {χ : R →+* R}
    (hc : χ w = 0) (hw : ∀ x, w * x = w * χ x) : w^2 = 0 := by
  rw [pow_two, hw w, hc, mul_zero]

/-- Core coefficient formula of §312.
    A is the group of points under tensor product, δ sends a point
    to its characteristic function, and w is the constant one function. -/
theorem indicator (δ : A →* R) (w : R) (χ : R →+* R)
    (hc : χ w = 0) (hw : ∀ x, w * x = w * χ x) (hn : ∀ x, χ (δ x) = 1)
    (K : A) (L : List A) {P T : R[X]} {b : R} {e k : ℕ}
    (hd : P.natDegree ≤ e) (hh : P.coeff e = δ K)
    (hp : ∀ i, χ (P.coeff i) = (e.choose i : R))
    (ht : SignedTail T b (k*e+L.length)) (hr : 2 ≤ k*e+L.length) :
    ((P + C w * (X^e * T))^(k+1) * jumps (L.map δ)).coeff ((k+1)*e+L.length) =
      δ (K ^ (k+1) * L.prod) := by
  have hol : ∀ x ∈ L.map δ, χ x = 1 := by
    intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    exact hn y
  have h := peak w χ (square_zero hc hw) hw hd (jumps_degree (L.map δ))
    (macdonald hp) (jumps_integral χ _ hol)
    (k := k) (b := b) (T := T) (by simpa only [List.length_map] using ht)
    (by simpa only [List.length_map] using hr)
  rw [jumps_top, hh, List.length_map, ← map_list_prod, ← map_pow, ← map_mul] at h
  exact h

end AbelVolume
