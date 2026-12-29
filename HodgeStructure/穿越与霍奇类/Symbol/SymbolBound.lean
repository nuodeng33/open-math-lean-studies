import SymbolSpan

noncomputable section
open Polynomial
namespace PeriodSymbols
variable {K : Type*} [Field K] {A B : K} {m : ℕ}
open Module Finset
variable {W : K[X]} {R : ℕ → Submodule K K[X]}

attribute [local instance] finiteS

/-- Homogeneous relations after setting y=1. Retaining a relation
means multiplying by y. The other inclusion means multiplying by x. -/
structure System (A B : K) (W : K[X]) (m : ℕ) (R : ℕ → Submodule K K[X]) : Prop where
  inside : ∀ n, R n ≤ small K n
  keep : ∀ n, R n ≤ R (n+1)
  move : ∀ n p, p ∈ R n → X*p ∈ R (n+1)
  first : U A m ∈ R m
  second : V B ∈ R m
  third : W ∈ R m

def gain (R : ℕ → Submodule K K[X]) (n : ℕ) := n+1-finrank K (R n)

def profile (m n : ℕ) := if n < m then n+1 else 2*m-2-n

variable (sys : System A B W m R)
include sys

theorem times_pow (p : K[X]) (n : ℕ) (hp : p ∈ R n)
    (j i : ℕ) (hi : i ≤ j) : X^i*p ∈ R (n+j) := by
  induction j generalizing i with
  | zero =>
    obtain rfl : i = 0 := by omega
    simpa using hp
  | succ j ih =>
    cases i with
    | zero =>
      exact sys.keep (n+j) (ih 0 (by omega))
    | succ i =>
      rw [pow_succ',mul_assoc]
      exact sys.move (n+j) _ (ih i (by omega))

theorem multiplying (p : K[X]) (n : ℕ) (hp : p ∈ R n)
    (q : K[X]) (j : ℕ) (hq : q.natDegree ≤ j) :
    q*p ∈ R (n+j) := by
  rw [q.as_sum_range_C_mul_X_pow,sum_mul]
  apply Submodule.sum_mem
  intro i hi
  rw [mul_assoc,C_mul']
  apply Submodule.smul_mem
  exact times_pow sys p n hp j i (by have := mem_range.mp hi; omega)

theorem included (j : ℕ) : idealRow A B W m j ≤ R (m+j) := by
  rintro _ ⟨⟨p,q,c⟩,rfl⟩
  change p.val*U A m+q.val*V B + C c*X^j*W ∈ R (m+j)
  rw [mul_assoc (C c),C_mul']
  exact Submodule.add_mem _ (Submodule.add_mem _
      (multiplying sys _ _ sys.first _ _ (bounded.mp p.property))
      (multiplying sys _ _ sys.second _ _ (bounded.mp q.property)))
      (Submodule.smul_mem _ c (times_pow sys _ _ sys.third j j le_rfl))

theorem counted (h : Smooth A B) (hm : 2 ≤ m) (hW : Third A B m W)
    {j : ℕ} (hj : j ≤ m-2) : 2*j+3 ≤ finrank K (R (m+j)) := by
  let : FiniteDimensional K (R (m+j)) := Submodule.finiteDimensional_of_le (sys.inside _)
  rw [← dim_comb h hm hW hj]
  exact Submodule.finrank_mono (included sys j)

theorem step_full (n : ℕ) (hn : R n = small K n) : R (n+1) = small K (n+1) := by
  refine le_antisymm (sys.inside _) ?_
  intro p hp
  have hd := bounded.mp hp
  rw [p.as_sum_range_C_mul_X_pow]
  apply Submodule.sum_mem
  intro i hi
  have he := mem_range.mp hi
  rw [C_mul']
  apply Submodule.smul_mem
  cases i with
  | zero =>
    apply sys.keep
    rw [hn,bounded,natDegree_X_pow]
    omega
  | succ i =>
    rw [pow_succ']
    apply sys.move
    rw [hn,bounded,natDegree_X_pow]
    omega

theorem all_full (h : Smooth A B) (hm : 2 ≤ m) (hW : Third A B m W)
    (n : ℕ) (hn : 2*m-2 ≤ n) : R n = small K n := by
  have hb : R (2*m-2) = small K (2*m-2) := by
    apply Submodule.eq_of_le_of_finrank_le (sys.inside _)
    have ht := counted sys h hm hW (le_refl (m-2))
    rw [dim_small]
    rw [show m+(m-2)=2*m-2 by omega] at ht
    omega
  induction n, hn using Nat.le_induction with
  | base => exact hb
  | succ i _ ih => exact step_full sys i ih

theorem upper (h : Smooth A B) (hm : 2 ≤ m) (hW : Third A B m W)
    (n : ℕ) : gain R n ≤ profile m n := by
  unfold profile gain
  split
  · omega
  by_cases hn : 2*m-2 ≤ n
  · rw [all_full sys h hm hW n hn,dim_small]
    omega
  · have ht := counted sys h hm hW (show n-m ≤ m-2 by omega)
    rw [show m+(n-m)=n by omega] at ht
    omega

end PeriodSymbols
end