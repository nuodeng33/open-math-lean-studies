import ShoalLine
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Data.Nat.Factorization.Basic
open Polynomial Finset

namespace LocalArity
noncomputable section

def signs (h : ℕ) := (2*h).divisors \ h.divisors
def law (h : ℕ) : Ideal ℤ[X] := Ideal.span {X^h + 1}
def cycl (j : ℕ) : Ideal ℤ[X] := Ideal.span {cyclotomic j ℤ}
variable {h j : ℕ}

theorem signs_iff (hh : 0 < h) : j ∈ signs h ↔ j ∣ 2*h ∧ ¬j ∣ h := by
  simp [signs,Nat.mem_divisors,hh.ne']

theorem factor (hh : 0 < h) : (∏ j ∈ signs h, cyclotomic j ℤ) = X^h + 1 := by
  have hn : 2*h ≠ 0 := by omega
  have hz : (X^h - 1 : ℤ[X]) ≠ 0 := by simpa using X_pow_sub_C_ne_zero hh (1 : ℤ)
  apply mul_left_cancel₀ hz
  rw [signs,X_pow_sub_one_mul_prod_cyclotomic_eq_X_pow_sub_one_of_dvd ℤ (dvd_mul_left h 2) hn,
    mul_comm 2 h,pow_mul]
  ring

theorem cycl_product (S : Finset ℕ) {x : ℤ[X]} (h : ∀ j ∈ S, x ∈ cycl j) :
    (∏ j ∈ S, cyclotomic j ℤ) ∣ x := by
  have hm : (∏ j ∈ S, cyclotomic j ℤ).Monic := monic_prod_of_monic _ _ fun j _ =>
    cyclotomic.monic j ℤ
  let f := Int.castRingHom ℚ
  apply (Polynomial.map_dvd_map f (Int.cast_injective) hm).mp
  simp only [f,Polynomial.map_prod,map_cyclotomic_int]
  refine prod_dvd_of_coprime (fun _ _ _ _ hne => cyclotomic.isCoprime_rat hne) ?_
  intro j hj
  have hd := Ideal.mem_span_singleton.mp (h j hj)
  rw [← map_cyclotomic_int j ℚ]
  exact (Polynomial.map_dvd_map f (Int.cast_injective) (cyclotomic.monic j ℤ)).mpr hd

theorem split_law (hh : 0 < h) :
    law h = layers cycl (signs h) := by
  ext x
  rw [in_layer,law,Ideal.mem_span_singleton,← factor hh]
  refine ⟨?_,cycl_product _⟩
  intro hd j hj
  exact Ideal.mem_span_singleton.mpr ((dvd_prod_of_mem _ hj).trans hd)

end
end LocalArity
