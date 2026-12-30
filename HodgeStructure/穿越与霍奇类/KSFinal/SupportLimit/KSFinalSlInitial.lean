import KSFinalSlRadius

namespace KSFinal
namespace SupportLimit

open Finset

variable {A R K : Type*} [CommRing R] [CommRing K]

/-- Flat closure only needs the parameter to be regular. The
coordinate ring of the closure need not be a domain. -/
theorem vanish_power {s : R} (reg : ∀ u : R, s*u = 0 → u = 0) (n : ℕ)
    (u : R) (h : s^n * u = 0) : u = 0 := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ',mul_assoc] at h
    exact ih (reg _ h)

theorem initial (S : Finset A) (p : A → ℕ) (u : A → R) (s : R)
    (reg : ∀ x : R, s*x = 0 → x = 0)
    (f : R →+* K) (zero : f s = 0) (x : A) (m : x ∈ S)
    (least : ∀ y ∈ S, y ≠ x → p x < p y)
    (h : ∑ y ∈ S, s^(p y) * u y = 0) : f (u x) = 0 := by
  classical
  have rem : ∑ y ∈ S, s^(p y-p x)*u y = 0 := by
    apply vanish_power reg (p x)
    rw [mul_sum]
    refine Eq.trans (sum_congr rfl ?_) h
    intro y hy
    have le : p x ≤ p y := by
      by_cases e : y = x
      · rw [e]
      exact (least y hy e).le
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le le]
  have e := congrArg f rem
  rw [map_sum,map_zero,sum_eq_single_of_mem x m] at e
  · simpa using e
  intro y hy ne
  rw [map_mul,map_pow,zero,zero_pow (by have := least y hy ne; omega),zero_mul]

theorem leading (S : Finset A) (p : A → ℕ) (unit coeff : A → R) (s : R)
    (reg : ∀ x : R, s*x = 0 → x = 0)
    (f : R →+* K) (zero : f s = 0) (x : A) (m : x ∈ S)
    (least : ∀ y ∈ S, y ≠ x → p x < p y)
    (nz : IsUnit (f (unit x)))
    (h : ∑ y ∈ S, s^(p y) * (unit y * coeff y) = 0) : f (coeff x) = 0 := by
  have z := initial S p (fun y => unit y * coeff y) s reg f zero x m least h
  rw [map_mul] at z
  exact nz.mul_right_inj.mp (z.trans (mul_zero _).symm)

end SupportLimit
end KSFinal
