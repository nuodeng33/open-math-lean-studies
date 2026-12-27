module

public import LogRank.RamseyUpper

/-! Simultaneously forbid a large independent set and a large
clique with small real rank. The power can be any rational
strictly below log base three of three halves. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FourTree

open Finset Grid Signal LogRank.Positive
variable {n t m q N k u p d a : ℕ}

set_option synthInstance.maxSize 2048

variable {l : ℕ}

variable {v : ℕ}

def factor (n : ℕ) := 3^n / (1428*2^n)

theorem factor_price (n : ℕ) : 3^n < 1428*2^n*(factor n+1) := by
  rw [Nat.mul_comm]
  exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)

theorem factor_growth (hv : 0 < v) (h : 2^v*3^u < 3^v) :
    ∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, m ≤ n → width n ^ u ≤ factor n ^ v := by
  obtain ⟨m,hm,he⟩ := beats_polynomial (by positivity) h (2856^v*2^u) u
  refine ⟨m,hm,fun n hn => ?_⟩
  have hp := hm.trans_le hn
  have ha : (2856*2^n)^v * width n ^ u ≤ (3^n)^v := by
    have ht : width n ≤ (2*n)*3^n := by
      rw [width,Nat.mul_comm (3^n)]
      exact Nat.mul_le_mul_right _ (by omega)
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht u)).trans
    rw [mul_pow,mul_pow (2*n),mul_pow 2 n,← pow_mul (2:ℕ) n v,Nat.mul_comm n v,
      pow_mul (2:ℕ) v,← pow_mul (3:ℕ) n u,Nat.mul_comm n u,pow_mul (3:ℕ) u,
      ← pow_mul (3:ℕ) n v,Nat.mul_comm n v,pow_mul (3:ℕ) v]
    have hb := he n hn
    rw [mul_pow (2^v)] at hb
    exact (le_of_eq (by ring)).trans hb
  have h₁ : 2856*2^n ≤ 3^n := (Nat.pow_le_pow_iff_left hv.ne').mp
    ((Nat.le_mul_of_pos_right _ (pow_pos ((by decide : 0 < 2).trans_le (width_bounds hp).1) _)).trans ha)
  have ht := factor_price n
  have hu : 3^n ≤ 2856*2^n * factor n := by
    rw [Nat.mul_add,Nat.mul_one] at ht
    nlinarith only [h₁,ht]
  have hx := ha.trans (Nat.pow_le_pow_left hu v)
  rw [mul_pow (2856*2^n)] at hx
  exact Nat.le_of_mul_le_mul_left hx (by positivity)

def RamseyPower (u v : ℕ) : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∃ p : ℕ, height N ^ u ≤ p^v ∧ ∃ g : Layer N, Function.swap g = g ∧
      (∀ i, g i i = true) ∧ (bitMatrix g).rank^p ≤ N ∧ ¬ mono g (homogeneousSize N)

theorem ramsey_power (hv : 0 < v) (h : 2^v*3^u < 3^v) : RamseyPower u v := by
  obtain ⟨m,hm,he⟩ := factor_growth hv h
  refine ⟨2^(width m),fun N hN => ?_⟩
  have hp : 2 ≤ N := le_trans (Nat.pow_le_pow_right
    (by decide : 0 < 2) (show 1 ≤ width m from (show 1 ≤ 2 by decide).trans
      (width_bounds hm).1)) hN
  obtain ⟨n,_,hn,_,g,hs,hd,hr,hc⟩ := ramsey_gap hp
  have ht : m ≤ n := by
    have hx := Nat.log_mono_right (b := 2) hN
    rw [Nat.log_pow (by decide)] at hx
    have hy : width m < width n := (Nat.lt_succ_of_le hx).trans_le hn
    by_contra! hz
    exact hy.not_ge (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hz.le)
      (Nat.succ_le_succ hz.le))
  refine ⟨factor n,(Nat.pow_le_pow_left hn _).trans (he n ht),g,hs,hd,?_,hc⟩
  apply (Nat.pow_le_pow_iff_left (by positivity : (3:ℕ)^n ≠ 0)).mp
  rw [← pow_mul,Nat.mul_comm (factor n),pow_mul]
  apply (Nat.pow_le_pow_left hr _).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (Nat.mul_div_le _ _)

set_option exponentiation.threshold 1100 in
set_option maxRecDepth 3000 in
theorem ramsey_example : RamseyPower 369 1000 := ramsey_power (by decide) (by decide)

end LogRank.FourTree
