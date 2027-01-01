import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace KSBeryl
open Finset

theorem price_grain {q x e : ℕ} (miss : q ≤ x+4) (cap : x ≤ q)
    (gap : 3*x*x ≤ 3*x+2*e) :
    3*q^2 ≤ 27*q+2*e := by
  have h := Nat.mul_le_mul_right (q+x) miss
  nlinarith only [h,cap,gap]

theorem price_row {q k : ℕ} (x e : ℕ → ℕ)
    (miss : ∀ i < k, q ≤ x i+4)
    (cap : ∀ i < k, x i ≤ q)
    (gap : ∀ i < k, 3*x i*x i ≤ 3*x i+2*e i) :
    3*(q^2*k) ≤ 27*(q*k)+2*(∑ i ∈ range k, e i) := by
  have h : ∑ _i ∈ range k, 3*q^2 ≤ ∑ i ∈ range k, (27*q+2*e i) := by
    refine sum_le_sum ?_
    intro i hi
    rw [mem_range] at hi
    exact price_grain (miss i hi) (cap i hi) (gap i hi)
  rw [sum_add_distrib, sum_const, sum_const, card_range, nsmul_eq_mul,
      nsmul_eq_mul, ← mul_sum] at h
  nlinarith only [h]

theorem rank_row {k : ℕ} (d : ℕ → ℕ)
    (pos : ∀ i < k, 0 < d i)
    (inc : ∀ i j, i < j → j < k → d i < d j) :
    k^2 ≤ 2*(∑ i ∈ range k, d i) := by
  have lower : ∀ i < k, i+1 ≤ d i := by
    intro i hi
    induction i with
    | zero => exact pos 0 hi
    | succ i ih =>
      have h := inc i (i+1) (Nat.lt_succ_self _) hi
      exact Nat.le_trans (Nat.succ_le_succ (ih (by omega))) h
  have bound : ∀ j ≤ k, j^2 ≤ 2*(∑ i ∈ range j, d i) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ]
      nlinarith only [ih (by omega),lower j hj]
  exact bound k le_rfl

structure Ledger (N r u D : ℕ) where
  b : ℕ → ℕ
  x : ℕ → ℕ → ℕ
  e : ℕ → ℕ → ℕ
  d : ℕ → ℕ → ℕ
  total : ∑ q ∈ range N, q*b q = r
  excess : ∑ q ∈ range N, ∑ i ∈ range (b q), e q i ≤ 3*D+27
  degree : ∑ q ∈ range N, ∑ i ∈ range (b q), d q i ≤ u
  miss : ∀ q < N, ∀ i < b q, q ≤ x q i+4
  cap : ∀ q < N, ∀ i < b q, x q i ≤ q
  gap : ∀ q < N, ∀ i < b q, 3*x q i*x q i ≤ 3*x q i+2*e q i
  pos : ∀ q < N, ∀ i < b q, 0 < d q i
  inc : ∀ q < N, ∀ i j, i < j → j < b q → d q i < d q j

variable {N r u D : ℕ}

theorem sum_square (L : Ledger N r u D) :
    ∑ q ∈ range N, q^2*L.b q ≤ 9*r+2*D+18 := by
  have h : ∑ q ∈ range N, 3*(q^2*L.b q) ≤
      ∑ q ∈ range N, (27*(q*L.b q)+2*(∑ i ∈ range (L.b q), L.e q i)) := by
    apply sum_le_sum
    intro q hq
    rw [mem_range] at hq
    exact price_row (L.x q) (L.e q) (L.miss q hq) (L.cap q hq) (L.gap q hq)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, L.total] at h
  have he := L.excess
  omega

theorem sum_price (L : Ledger N r u D) :
    ∑ q ∈ range N, (L.b q)^2 ≤ 2*u := by
  have h : ∑ q ∈ range N, (L.b q)^2 ≤
      ∑ q ∈ range N, 2*(∑ i ∈ range (L.b q), L.d q i) := by
    apply sum_le_sum
    intro q hq
    rw [mem_range] at hq
    exact rank_row (L.d q) (L.pos q hq) (L.inc q hq)
  rw [← mul_sum] at h
  exact h.trans (Nat.mul_le_mul_left _ L.degree)

end KSBeryl