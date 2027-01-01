module

public import LogRank.RillRunReady
public import LogRank.FrostScale
public import LogRank.SlopeWidth

/-! A shared root, detector radix and width budget for the entire run. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RillRun

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
variable {X Y Z V I : Type} {a b d e j k l m n p q r s t u v B C G K L : ℕ}
    {f : X → Y → Bool} {c : ℝ}

def period (n : ℕ) := n*(8*(16*n))
def size (n : ℕ) := 256*n^4
def capacity (n : ℕ) := 256*n^2*(n-1)*(n+1)
def rounds (n : ℕ) := 32*n^2+1
def slot (n : ℕ) := 32768*n^2
def grades (n : ℕ) := 2 * slot n
def tally (n : ℕ) := (64*n^2+8*n+133)/131
def exponent (n k : ℕ) := n*(2*k+2)
def charge (n B t : ℕ) := B^3*(2*n^2)^t

structure Plan (n p s B k L : ℕ) (c : ℝ) : Prop extends Parameters p s B where
  large : 8 ≤ n
  many : 4*n^2 ≤ p
  count : k = size n*p
  room : 2*(k:ℝ) ≤ c^(n+1)
  root : c^n = (s:ℝ)
  high : (2:ℝ)^6400 ≤ c
  bound : 2^400*((n:ℝ)+1)^6 ≤ c
  wide : (2*n^2*grades n)^(rounds n*p) ≤ B
  price : 2^(256*k) ≤ B
  radix : (L:ℝ) = c^p
  valid : Frost.Scale (16*n) (exponent n k) L

theorem large_size (hn : 8 ≤ n) : rounds n ≤ size n ∧ n*(16*n^2+1) ≤ size n := by
  unfold rounds size
  have ht : 1 ≤ n^2 := one_le_pow₀ (by omega)
  have hu : n^2 ≤ n^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hv : n^3 ≤ n^4 := Nat.pow_le_pow_right (by omega) (by decide)
  constructor
  · omega
  have hh := Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) n
  nlinarith only [hu,hv,hh]

theorem capacity_le (n : ℕ) : capacity n ≤ size n := by
  have ht : (n-1)*(n+1) ≤ n^2 := by
    cases n with
    | zero => decide
    | succ n => rw [Nat.add_sub_cancel]; nlinarith
  rw [capacity, mul_assoc]
  exact (Nat.mul_le_mul_left _ ht).trans_eq (by unfold size; ring)

namespace Plan
variable (h : Plan n p s B k L c)
include h

theorem order : 1 ≤ k := by
  rw [h.count]
  have := h.large
  have := h.toParameters.pos
  unfold size
  exact Nat.succ_le_of_lt (by positivity)

theorem span : rounds n*p ≤ k := by
  rw [h.count]
  exact Nat.mul_le_mul_right _ (large_size h.large).1

theorem floor : 1000 ≤ c :=
  le_trans (by norm_num : (1000:ℝ) ≤ 2^10)
    ((pow_le_pow_right₀ (by norm_num) (by decide : 10 ≤ 6400)).trans h.high)

theorem one : 1 ≤ c := (by norm_num : (1:ℝ) ≤ 1000).trans h.floor

theorem base : (B:ℝ) = c^(n*p) := by rw [pow_mul,h.root,h.power,Nat.cast_pow]

theorem perfect : L^n = B := by
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_pow,h.radix,← pow_mul,Nat.mul_comm,h.base]

theorem pay : (2:ℝ)^(256*k) ≤ B := by exact_mod_cast h.price

theorem cap : 2*k+1034 ≤ B := by
  have hn := h.large
  have hp := h.toParameters.pos
  have hk : 8 ≤ k := by
    rw [h.count]
    exact (hn.trans (Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) n)).trans
      ((Nat.le_mul_of_pos_left (n^4) (by decide : 0 < 256)).trans (Nat.le_mul_of_pos_right _ hp))
  exact le_trans (by omega : 2*k+1034 ≤ 256*k) (Nat.lt_two_pow_self.le.trans h.price)

theorem length (hj : j ≤ rounds n*p) :
    lastLength j k + lastLength j k + 1 ≤ B := by
  have hm := hj.trans h.span
  have hk := h.order
  rw [length_eq]
  have ht : 4^j*k ≤ 2^(2*j+k) := by
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
  have hr : 2^(2*j+k+2) ≤ B :=
    (Nat.pow_le_pow_right (by decide) (by omega)).trans h.price
  rw [pow_add] at hr
  have hl : 1 ≤ 2^(2*j+k) := Nat.one_le_pow _ _ (by decide)
  omega

theorem calls (hj : j ≤ rounds n*p) : 2*k*j ≤ B := by
  have hm := hj.trans h.span
  have hk := h.order
  have ht : 2*k*j ≤ 2^1*2^k*2^k :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 Nat.lt_two_pow_self.le)
      (hm.trans Nat.lt_two_pow_self.le)
  rw [← pow_add,← pow_add] at ht
  exact ht.trans ((Nat.pow_le_pow_right (by decide) (by omega)).trans h.price)

end Plan

end LogRank.RillRun
