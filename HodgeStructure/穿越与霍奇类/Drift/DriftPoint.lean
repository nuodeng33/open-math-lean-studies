import DriftTest

noncomputable section
namespace MovingPole
open PowerSeries IsLocalRing Matrix
open scoped Polynomial
attribute [local instance] jetLocal jetComplete
variable {K : Type*} [Field K] {n k h : ℕ}

def parameter (K : Type*) [Field K] (n k : ℕ) : J K n :=
  Ideal.Quotient.mk _ (X^k)

theorem parameterPower (K : Type*) [Field K] (n k h : ℕ) :
    parameter K n k ^ h = 0 ↔ n < k*h := by
  rw [parameter,←map_pow,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton,←pow_mul]
  exact pow_dvd_pow_iff (prime_X.ne_zero) (prime_X.not_isUnit)

theorem parameterNonzero (K : Type*) [Field K] (k : ℕ) : parameter K k k ≠ 0 := by
  have he := parameterPower K k k 1
  simpa using mt he.mp (by simp)

theorem restricted (hkn : k ≤ n) :
    cut K hkn (parameter K n k) = parameter K k k := by
  rw [parameter,cut,Ideal.Quotient.factor_mk,parameter]

theorem atCentre (K : Type*) [Field K] (n : ℕ) (hk : 0 < k) :
    residue (J K n) (parameter K n k) = 0 := by
  have ht := (parameterPower K n k (n+1)).mpr (by
    have := Nat.mul_le_mul_right (n+1) (show 1 ≤ k from hk)
    rw [one_mul] at this
    omega)
  by_contra hn
  exact (pow_ne_zero (n+1) hn) (by rw [←map_pow,ht,map_zero])

theorem atTerm (K : Type*) [Field K] (n : ℕ) (hk : 0 < k) (h : ℕ) :
    (term X (C (parameter K n k)) h).map (residue (J K n)) = X^h := by
  rw [mapped,map_X,map_C,atCentre K n hk,map_zero,atZero]

theorem atHeight (K : Type*) [Field K] (n : ℕ) (hk : 0 < k) (h : ℕ) :
    central (term X (C (parameter K n k)) h) = h := by
  rw [central,atTerm K n hk,order_X_pow,ENat.toNat_natCast]

end MovingPole
