import ConicLift
import Mathlib.Data.Nat.Factorization.Basic
namespace Conic
open MvPolynomial

structure Relation (I : Type*) (N r p : ℕ) where
  F : MvPolynomial I ℤ
  Q : MvPolynomial I ℤ
  L : MvPolynomial I ℤ
  G : MvPolynomial I ℤ
  key : (N : MvPolynomial I ℤ)*F = r*L + Q*G
  nonzero : reduce p Q ≠ 0
  passes : ¬reduce p Q ∣ reduce p L

variable {I : Type*} {N r p : ℕ}

theorem prime_power [Fact p.Prime] (X : Relation I N r p) (k : ℕ) (h : p^k ∣ N) :
    p^k ∣ r := by
  have hd : (p:ℤ)^k ∣ (N:ℤ) := by
    rw [←Int.natCast_pow,Int.natCast_dvd_natCast]
    exact h
  have key : ((N:ℤ) : MvPolynomial I ℤ)*X.F =
      ((r:ℤ) : MvPolynomial I ℤ)*X.L + X.Q*X.G := by
    simpa only [Int.cast_natCast] using X.key
  have t := full_order X.F X.Q X.L X.G X.nonzero X.passes key k hd
  rwa [← Int.natCast_pow, Int.natCast_dvd_natCast] at t

theorem combine (X : ∀ p : ℕ, p.Prime → p ∣ N → Nonempty (Relation I N r p)) :
    N ∣ r := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hk
  cases k with
  | zero => simp
  | succ j =>
    have hn : p ∣ N := dvd_trans (dvd_pow_self p (Nat.succ_ne_zero _)) hk
    let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨t⟩ := X p hp hn
    exact prime_power t _ hk

end Conic
