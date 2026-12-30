import ChordDigit
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Degree

namespace CycleRead
open Polynomial Finset
noncomputable section

variable {m h d : ℕ}

def centre (m : ℕ) (c : ℤ) : ℤ := -1 - (m : ℤ)*c

theorem eval_bound {P : ℤ[X]} (hp : hidden m d P)
    {a : ℤ} (ha : (m : ℤ) ∣ a) : (m : ℤ)^(d+1) ∣ P.eval a := by
  rw [eval_eq_sum_range]
  refine Finset.dvd_sum fun i _ => ?_
  by_cases h : i ≤ d
  · convert mul_dvd_mul (hp i h) (pow_dvd_pow_of_dvd ha i) using 1
    rw [←pow_add,show d+1-i+i=d+1 by omega]
  · exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ (by omega : d+1 ≤ i))
      (pow_dvd_pow_of_dvd ha i)) _

theorem centre_pow (hm : 0 < m) (ho : Odd h) (hd : m^d ∣ h) (c : ℤ) :
    (m : ℤ)^(d+1) ∣ (centre m c)^h+1 := by
  have hh := eval_bound (translate hm ho hd) (a := -((m : ℤ)*c))
    (dvd_neg.mpr (dvd_mul_right _ _))
  rw [rel,eval_add,eval_pow,eval_add,eval_X,eval_C,eval_one,add_comm (-((m : ℤ)*c))] at hh
  simpa only [centre,sub_eq_add_neg] using hh

theorem shifted (hm : 0 < m) (ho : Odd h) (hd : m^d ∣ h) (c : ℤ) :
    hidden m d (taylor (centre m c) (X^h+1)) := by
  intro i hi
  rw [map_add,taylor_X_pow,taylor_one,coeff_add,coeff_X_add_C_pow,C_1,coeff_one]
  rcases i.eq_zero_or_pos with hz|hz
  · simpa [hz] using centre_pow hm ho hd c
  rw [ite_eq_right hz.ne',add_zero]
  apply dvd_mul_of_dvd_right
  exact_mod_cast choose_bound hm hd hz hi

theorem read_centre (m : ℕ) (P : ℤ[X]) (c : ℤ) :
    (m : ℤ) ∣ P.eval (centre m c) ↔ (m : ℤ) ∣ P.eval (-1) := by
  have h : (m : ℤ) ∣ centre m c - (-1) := by
    rw [centre,sub_right_comm,sub_self,zero_sub]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  have ht := dvd_trans h (sub_dvd_eval_sub _ _ P)
  exact ⟨fun h1 => by simpa using dvd_sub h1 ht,fun h2 => by simpa using dvd_add ht h2⟩

end
end CycleRead
