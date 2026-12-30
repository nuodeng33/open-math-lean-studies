module

public import LogRank.BeaconForms

/-! A scale for each round and a fixed threshold for the inverse update. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Beacon

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Compression
variable {X Y Z I : Type} {H j k u d m q r : ℕ} {n a b t : ℝ}
variable [Fintype I] {A D : Matrix I I ℝ}

structure Size (H : ℕ) (n : ℝ) : Prop where
  height : 16 ≤ H
  value : n = 2^H

def cap (n : ℝ) (j : ℕ) := n^6 / 2^j

def tol (n : ℝ) := 1/n^6

namespace Size

variable (h : Size H n)
include h

theorem room : 32 ≤ n ∧ 10*(H:ℝ) ≤ n/2 := by
  have he : 32 ≤ (2:ℕ)^H ∧ 20*H ≤ (2:ℕ)^H := by
    have hh := h.height
    clear h
    induction H, hh using Nat.le_induction with
    | base => decide
    | succ H hh ih => rw [pow_succ]; omega
  rw [h.value]
  exact ⟨by exact_mod_cast he.1, by
    have ho : 20*(H:ℝ) ≤ (2:ℝ)^H := by exact_mod_cast he.2
    linarith only [ho]⟩

theorem two : 2 ≤ n := by linarith only [h.room.1]

theorem pos : 0 < n := by linarith only [h.two]

theorem last : cap n (10*H) = 1/n^4 := by
  have h₀ := h.pos
  have hh : (2:ℝ)^(10*H) = n^10 := by rw [h.value,← pow_mul,Nat.mul_comm]
  rw [cap,hh,show n^10 = n^4*n^6 by rw [← pow_add]]
  field_simp

theorem still (hj : j ≤ 10*H) :
    0 < cap n j ∧ n*tol n ≤ cap n j/32 ∧ 1/n^8 ≤ cap n j := by
  have hl : 1/n^4 ≤ cap n j := by
    rw [← h.last,cap,cap]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num) hj)
  have h₀ := h.pos
  refine ⟨lt_of_lt_of_le (by positivity) hl,?_,?_⟩
  · apply le_trans _ (div_le_div_of_nonneg_right hl (by norm_num : (0:ℝ) ≤ 32))
    rw [tol]
    have := h.room.1
    field_simp
    linarith
  exact le_trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (show 1 ≤ n by linarith only [h.two]) (by decide))) hl

theorem price : n*(1/n^30) ≤ 1/n^28 := by
  have h₀ := h.pos
  have h₁ : 1 ≤ n := by linarith only [h.two]
  field_simp
  exact h₁

theorem read : cap n (10*H) * n^2 < 1 := by
  have h₀ := h.pos
  have := h.two
  rw [h.last]
  field_simp
  nlinarith

end Size

theorem cap_succ (n : ℝ) (j : ℕ) : cap n (j+1) = cap n j/2 := by
  rw [cap,cap,pow_succ (2:ℝ) j]
  ring

end LogRank.Beacon
