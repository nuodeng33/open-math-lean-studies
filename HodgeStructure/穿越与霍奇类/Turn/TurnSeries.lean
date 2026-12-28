import TurnBasic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse

open Finset
open scoped Classical
noncomputable section
namespace SpectralMenu

open PowerSeries
abbrev Coef := Polynomial ℂ
abbrev Series := PowerSeries Coef

namespace Block
abbrev U : Coef := Polynomial.X
abbrev const (x : ℂ) : Coef := Polynomial.C x
abbrev u : Series := C U
abbrev lift (x : ℂ) : Series := C (const x)

/-- Coefficients of V = x + a s V - u^(p-2) s^p V^2.
Using p = m+1 avoids a zero-step recursion. -/
def term (m : ℕ) (a x : ℂ) : ℕ → Coef
  | 0 => const x
  | n+1 => const a * term m a x n -
       U^(m-1) * (if m ≤ n then
         ∑ i ∈ (antidiagonal (n-m)).attach,
           term m a x i.val.1 * term m a x i.val.2
         else 0)
termination_by n => n
decreasing_by
  all_goals first | omega | (have hh := mem_antidiagonal.mp i.property; omega)

def V (m : ℕ) (a x : ℂ) : Series := PowerSeries.mk (term m a x)

theorem expansion (m : ℕ) (a x : ℂ) :
    V m a x = lift x + lift a * (X * V m a x)
                       - C (U^(m-1)) * (X^(m+1) * (V m a x * V m a x)) := by
  ext1 i
  simp only [map_sub,map_add,lift,coeff_C,coeff_C_mul,coeff_X_pow_mul']
  rcases i with _|i
  · simp [V,term]
  have hx := coeff_X_pow_mul (V m a x) 1 i
  rw [pow_one] at hx
  rw [hx,ite_eq_right (Nat.succ_ne_zero i),zero_add]
  by_cases h : m ≤ i
  · rw [ite_eq_left (by omega),Nat.succ_sub_succ_eq_sub,coeff_mul]
    rw [← Finset.sum_attach]
    simp only [V,coeff_mk]
    rw [term,ite_eq_left h]
  rw [ite_eq_right (by omega)]
  simp only [V,coeff_mk]
  rw [term,ite_eq_right h]

theorem tail (m : ℕ) (a x : ℂ) (n : ℕ) :
    U^(m-1) ∣ coeff n (V m a x) - const (x * a^n) := by
  simp only [V,coeff_mk]
  induction n with
  | zero => simp [term,const]
  | succ n ih =>
    rw [term,sub_right_comm]
    apply dvd_sub
    · rw [show const (x*a^(n+1))=const a * const (x*a^n) by
             rw [show x*a^(n+1) = a*(x*a^n) by ring];exact map_mul _ _ _,← mul_sub]
      exact dvd_mul_of_dvd_right ih _
    exact dvd_mul_right _ _

end Block

end SpectralMenu
end
