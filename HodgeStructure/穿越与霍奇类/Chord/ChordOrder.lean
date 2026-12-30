import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

namespace CycleRead
open Polynomial Finset
noncomputable section

variable {m h d j : ℕ}

theorem cancel_small (hm : 0 < m) (hj : 0 < j) (hd : j ≤ d)
    {c : ℕ} (hc : m^d ∣ c*j) :
    m^(d+1-j) ∣ c := by
  by_cases hz : c=0
  · rw [hz]
    exact dvd_zero _
  rw [←Nat.factorization_le_iff_dvd (pow_ne_zero _ hm.ne') hz, Nat.factorization_pow]
  rw [←Nat.factorization_le_iff_dvd (pow_ne_zero _ hm.ne') (mul_ne_zero hz hj.ne'),
    Nat.factorization_pow,Nat.factorization_mul hz hj.ne'] at hc
  intro p
  have a := hc p
  simp only [_root_.smul_apply,smul_eq_mul,_root_.add_apply] at a ⊢
  by_cases h0 : m.factorization p = 0
  · simp [h0]
  have u := Nat.factorization_lt p hj.ne'
  have v : j-1 ≤ (j-1)*m.factorization p := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h0)
  have g : (d+1-j)*m.factorization p + (j-1)*m.factorization p = d*m.factorization p := by
    rw [←add_mul]
    congr 1
    omega
  omega

theorem choose_bound (hm : 0 < m) (hdh : m^d ∣ h) (hj : 0 < j) (hd : j ≤ d) :
    m^(d+1-j) ∣ h.choose j := by
  apply cancel_small hm hj hd
  cases h with
  | zero => simp [Nat.choose_eq_zero_of_lt hj]
  | succ h =>
    cases j with
    | zero => exact (lt_irrefl _ hj).elim
    | succ j =>
      rw [←Nat.add_one_mul_choose_eq]
      exact dvd_mul_of_dvd_left hdh _

def rel (h : ℕ) : ℤ[X] := (X+C (-1 : ℤ))^h+1

def hidden (m d : ℕ) (P : ℤ[X]) : Prop :=
  ∀ j : ℕ, j ≤ d → (m : ℤ)^(d+1-j) ∣ P.coeff j

theorem translate (hm : 0 < m) (ho : Odd h) (hdh : m^d ∣ h) :
    hidden m d (rel h) := by
  intro i hi
  rw [rel,coeff_add,coeff_X_add_C_pow,coeff_one]
  rcases i.eq_zero_or_pos with h0|h0
  · simp [h0,ho.neg_one_pow]
  rw [ite_eq_right h0.ne',add_zero]
  apply dvd_mul_of_dvd_right
  exact_mod_cast choose_bound hm hdh h0 hi

theorem factor {P Q : ℤ[X]} (hP : hidden m d P) (he : P ∣ Q) : hidden m d Q := by
  obtain ⟨R,rfl⟩ := he
  intro j hj
  rw [coeff_mul]
  apply Finset.dvd_sum
  intro x hx
  have h : x.1+x.2=j := Finset.mem_antidiagonal.mp hx
  apply dvd_mul_of_dvd_left
  exact dvd_trans (pow_dvd_pow _ (by omega : d+1-j ≤ d+1-x.1)) (hP x.1 (by omega))

end
end CycleRead
