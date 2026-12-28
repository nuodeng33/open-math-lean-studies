module

public import SharpLimits.Timing

@[expose] public section
namespace MultiplicationBudget.SharpLimits
open Packing Packing.Scale Pools CutRanks Variations AlgebraicBoundary Finset
noncomputable section

open Filter Topology

def pairCount (h : ℕ) := 4*h
def scope (h : ℕ) := 8*(pairCount h+1)
def tests (h j q : ℕ) := 2^(j+q)*scope h
def width (R j q z : ℕ) := R^j*(4^q*(512*z))
def price (h R j : ℕ) := 32*h*512*R^j
def minWidth (h R j q m : ℕ) := m/(price h R j*4^q)
def factor (h t : ℕ) := 2^(5*h^2*t)
def globalCost (h R j : ℕ) := 2^rate h*price h R j*(2*(2^j*scope h))*R

variable {m h R j q t : ℕ}

lemma price_pos (hp : 0 < h) (hr : 0 < R) : 0 < price h R j := by
  unfold price; positivity

lemma scope_pos (h : ℕ) : 0 < scope h := by unfold scope; positivity

lemma tests_pos (h j q : ℕ) : 0 < tests h j q := by
  have := scope_pos h
  unfold tests; positivity

lemma factor_pos (h t : ℕ) : 0 < factor h t := by unfold factor; positivity

lemma power_room (ph : 0 < h) (t : ℕ) :
    2^t * factor h t^2 ≤ 2^steps h t := by
  unfold factor steps rate
  rw [←pow_mul,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have := Nat.le_mul_of_pos_left t (show 0 < h^2 by positivity)
  linarith only [this,Nat.zero_le t]

lemma seed_lower (hp : 0 < h) (hr : 0 < R) (ht : 2^q ≤ t)
    (hm : 2^steps h t ≤ 2^rate h*m)
    (cube : globalCost h R j*t^3 ≤ 2^t) :
    factor h t^2*(2*tests h j q)*R ≤ minWidth h R j q m := by
  have p : 0 < price h R j := price_pos hp hr
  rw [minWidth,Nat.le_div_iff_mul_le (by positivity)]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^rate h by positivity)
  calc
    _ = (globalCost h R j*(2^q)^3)*factor h t^2 := by
      rw [tests,globalCost,pow_add,show (4:ℕ)^q = (2^q)^2 by
        rw [←pow_mul,Nat.mul_comm,pow_mul];rfl]
      ring
    _ ≤ (globalCost h R j*t^3)*factor h t^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _))
    _ ≤ 2^t*factor h t^2 := Nat.mul_le_mul_right _ cube
    _ ≤ _ := (power_room hp t).trans hm

theorem sufficient_seed (hp : 0 < h) (hr : 0 < R) (j : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ m : ℕ, 2^steps h t ≤ 2^rate h*m →
      factor h t^2*(2*tests h j (layers t))*R ≤ minWidth h R j (layers t) m := by
  filter_upwards [eventually_ge_atTop 128,cube_credit (globalCost h R j)] with t ht hcube
  exact fun _ hm => seed_lower hp hr (by have := (layer_bounds ht).1;omega) hm hcube

end
end MultiplicationBudget.SharpLimits
