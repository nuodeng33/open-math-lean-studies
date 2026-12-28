module

public import LogRank.NilStep
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Truncation in each variable separately. Products descend to the resulting quotient. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}


open MvPolynomial
variable [DecidableEq Z]

def box (Z : Type) [DecidableEq Z] (s : ℕ) : Ideal (MvPolynomial Z ℝ) where
  carrier := {P | ∀ a : Z →₀ ℕ, (∀ i, a i ≤ s) → P.coeff a = 0}
  zero_mem' := by intro a _; simp
  add_mem' := by
    intro P Q hP hQ a ha
    simp [show P.coeff a = 0 from hP a ha,show Q.coeff a = 0 from hQ a ha]
  smul_mem' := by
    intro P Q hQ a ha
    rw [smul_eq_mul,coeff_mul]
    apply sum_eq_zero
    rintro ⟨u,v⟩ huv
    have h : u+v = a := mem_antidiagonal.mp huv
    have hm (i : Z) : v i ≤ s :=
      (Nat.le_add_left (v i) (u i)).trans (show (u+v) i ≤ s by rw [h]; exact ha i)
    exact mul_eq_zero_of_right _ (hQ v hm)

def reduce (s : ℕ) : MvPolynomial Z ℝ →+* (MvPolynomial Z ℝ ⧸ box Z s) :=
  Ideal.Quotient.mk _

theorem reduce_zero {P : MvPolynomial Z ℝ} : reduce s P = 0 ↔
    ∀ a : Z →₀ ℕ, (∀ i, a i ≤ s) → P.coeff a = 0 :=
  Ideal.Quotient.eq_zero_iff_mem

theorem reduce_coeff {P Q : MvPolynomial Z ℝ} (h : reduce s P = reduce s Q)
    {a : Z →₀ ℕ} (ha : ∀ i, a i ≤ s) : P.coeff a = Q.coeff a := by
  have hp : reduce s (P-Q) = 0 := by rw [map_sub,h,sub_self]
  simpa [sub_eq_zero] using reduce_zero.mp hp a ha

theorem atom_power (i : Z) (s : ℕ) : reduce s (X i) ^ (s+1) = 0 := by
  rw [← map_pow,X_pow_eq_monomial,reduce_zero]
  intro a ha
  rw [coeff_monomial,ite_eq_right]
  intro he
  exact (Nat.not_succ_le_self s) (by simpa [he] using ha i)

def full (S : Finset Z) : MvPolynomial Z ℝ := ∏ i ∈ S, X i

theorem full_square {S : Finset Z} (h : S.Nonempty) : reduce 1 (full S) ^ 2 = 0 := by
  obtain ⟨i,hi⟩ := h
  have he : full S = X i * full (S.erase i) := (mul_prod_erase _ _ hi).symm
  rw [he,map_mul,mul_pow,show reduce 1 (X i) ^ 2 = 0 from atom_power i 1,zero_mul]

end LogRank.NilTest
