import SheetsLevel
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement

namespace IntegralSheets
open Matrix Finset
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def pulse : ℕ → ℕ
  | 0 => 1
  | k+1 => Nat.lcm (pulse k) (k+1)

theorem live (k : ℕ) : pulse k ≠ 0 := by
  induction k with
  | zero => exact one_ne_zero
  | succ k ih => exact Nat.lcm_ne_zero ih (Nat.succ_ne_zero k)

theorem single_divides {t k : ℕ} (ht : 0 < t) (hk : t ≤ k) : t ∣ pulse k := by
  induction k with
  | zero => exact False.elim ((not_le_of_gt ht) hk)
  | succ k ih =>
    rw [pulse]
    rcases hk.eq_or_lt with h|h
    · rw [h]
      exact Nat.dvd_lcm_right _ _
    · exact dvd_trans (ih (Nat.le_of_lt_succ h)) (Nat.dvd_lcm_left _ _)

theorem can_see {p e k : ℕ} (hp : p.Prime) (he : 0 < e) (h : p^e ∣ pulse k) :
    p^e ≤ k := by
  induction k with
  | zero =>
    have ht : 1 < p^e := one_lt_pow₀ hp.one_lt he.ne'
    exact False.elim ((not_le_of_gt ht) (Nat.le_of_dvd Nat.one_pos h))
  | succ k ih =>
    rw [pulse,hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero (live k) k.succ_ne_zero),
      Nat.factorization_lcm (live k) k.succ_ne_zero,Finsupp.sup_apply,le_sup_iff] at h
    rcases h with h|h
    · exact Nat.le_succ_of_le (ih ((hp.pow_dvd_iff_le_factorization (live k)).mpr h))
    · exact Nat.le_of_dvd (Nat.succ_pos _) ((hp.pow_dvd_iff_le_factorization k.succ_ne_zero).mpr h)

def limited (k d : ℕ) : Prop :=
    ∀ p e : ℕ, p.Prime → 0 < e → p^e ∣ d → p^e ≤ k

theorem primary {k d : ℕ} :
    d ∣ pulse k ↔ limited k d := by
  constructor
  · exact fun h p _ hp he hd => can_see hp he (dvd_trans hd h)
  · intro h
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p e hp hd
    rcases e.eq_zero_or_pos with he|he
    · simp [he]
    · exact single_divides (pow_pos hp.pos _) (h _ _ hp he hd)

def obstruction (L : Submodule ℤ (ι → ℤ)) (A : Tab ι) : ℕ :=
    addOrderOf ((exactly L 1).mkQ A)

omit [Fintype ι] [DecidableEq ι] in
theorem multiple {L : Submodule ℤ (ι → ℤ)} {A : Tab ι} {d : ℕ} :
    obstruction L A ∣ d ↔ (d : ℤ) • A ∈ exactly L 1 := by
  rw [obstruction,addOrderOf_dvd_iff_nsmul_eq_zero,← map_nsmul,
    Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,natCast_zsmul]

omit [DecidableEq ι] in
theorem membership {L : Submodule ℤ (ι → ℤ)} {d : ℕ} (hd : 0 < d) (A : Tab ι) :
    A ∈ exactly L d ↔ A ∈ plane L ∧ obstruction L A ∣ d := by
  rw [exact_level hd,multiple]

end
end IntegralSheets
