import DriftSeries
import Mathlib.RingTheory.Polynomial.Basic
noncomputable section
namespace MovingPole
open Polynomial
variable {R A B : Type*} [CommRing R] [IsDomain R] [CommRing A] [CommRing B]
variable {p y : R} {n k b : ℕ}

theorem recoverPower (hp : Prime p) (hd : p^n ∣ y^b) (hk : k*b < n) :
    p^(k+1) ∣ y := by
  induction k generalizing n y with
  | zero =>
      rw [zero_add,pow_one]
      exact hp.dvd_of_dvd_pow (dvd_trans (dvd_pow_self p (show n ≠ 0 by omega)) hd)
  | succ k ih =>
      rw [Nat.succ_mul] at hk
      have h := hp.dvd_of_dvd_pow (dvd_trans (dvd_pow_self p (show n ≠ 0 by omega)) hd)
      obtain ⟨z,rfl⟩ := h
      rw [mul_pow,show n = b+(n-b) by omega,pow_add] at hd
      obtain ⟨a,ha⟩ := hd
      rw [mul_assoc] at ha
      have hsmall : p^(n-b) ∣ z^b := ⟨a,mul_left_cancel₀ (pow_ne_zero b hp.ne_zero) ha⟩
      rw [pow_succ']
      exact mul_dvd_mul (dvd_refl _) (ih hsmall (by omega))

omit [IsDomain R] in
theorem liftPolynomial {φ : R →+* A} (hz : ∀ x, φ x = 0 ↔ p^n ∣ x)
    {f : R[X]} : f.map φ = 0 ↔ C p ^ n ∣ f := by
  rw [← _root_.map_pow, C_dvd_iff_dvd_coeff]
  constructor
  · intro h i
    rw [← hz, ← coeff_map,h,coeff_zero]
  · intro h
    ext i
    rw [coeff_map,coeff_zero,hz]
    exact h i

theorem recoverPolynomial (hp : Prime p) (φ : R →+* A) (hs : Function.Surjective φ)
    (hz : ∀ x, φ x = 0 ↔ p^n ∣ x)
    (π : A →+* B) (he : ∀ x, p^(k+1) ∣ x → π (φ x) = 0)
    {r : A[X]} (hr : r^b = 0) (hk : k*b < n) : r.map π = 0 := by
  obtain ⟨f,rfl⟩ := Polynomial.map_surjective φ hs r
  rw [← Polynomial.map_pow, liftPolynomial hz] at hr
  have h := recoverPower (prime_C_iff.mpr hp) hr hk
  rw [← _root_.map_pow, C_dvd_iff_dvd_coeff] at h
  ext i
  rw [coeff_map,coeff_map,coeff_zero]
  exact he _ (h i)

end MovingPole
