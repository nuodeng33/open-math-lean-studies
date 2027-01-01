import MosaicFrame

namespace KSMosaic
open Finset

variable {K : Type} [Field K] [CharZero K] {m r d : ℕ}

def starTo (U : Roots K r d) (e : Fin d) (x : Fin r × Fin m) (y : Fin m) : K :=
  if x.2 = y then forward U e x.1 else 0

def starBack (U : Roots K r d) (e : Fin d) (y : Fin m) (x : Fin r × Fin m) : K :=
  if y = x.2 then (m : K)⁻¹ * reverse U e x.1 else 0

theorem star_left (U : Roots K r d) (hr : 0 < r)
    (e : Fin d) (x y : Fin m) :
    (∑ z : Fin r × Fin m, starBack U e x z * starTo U e z y) =
         if x = y then (m : K)⁻¹ else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [starBack, starTo, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  by_cases h : x = y
  · simp only [h, ite_true]
    simp_rw [mul_assoc, ← mul_sum, dual_left U hr, mul_one]
  · simp [h]

omit [CharZero K] in
theorem star_right (U : Roots K r d)
    (x y : Fin r × Fin m) :
    (∑ e : Fin d, ∑ z : Fin m, starTo U e x z * starBack U e z y) =
         if x = y then (d : K) / (r*m) else 0 := by
  rcases x with ⟨i,k⟩
  rcases y with ⟨j,l⟩
  simp only [starTo, starBack, ite_mul, zero_mul, sum_ite_eq, mem_univ,
    ite_true, Prod.mk.injEq]
  by_cases h : k = l
  · subst l
    simp only [ite_true, and_true]
    simp_rw [mul_left_comm _ (m : K)⁻¹, ← mul_sum]
    rw [dual_right]
    by_cases jh : i = j
    · simp [jh, div_eq_mul_inv, mul_comm, mul_assoc]
    · simp [jh]
  · simp [h]

end KSMosaic
