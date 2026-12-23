module

public import SharpLimits.Widths

@[expose] public section
namespace MultiplicationBudget.SharpLimits
open Packing Packing.Scale Pools CutRanks Variations AlgebraicBoundary Finset
noncomputable section

open Filter

variable {m h R j q z t r K f g N : ℕ}

lemma admission_margin (ht : 2^q ≤ t) (bound : m < 2*K*4^q*z)
    (fee : f*t ≤ m) (easy : 4*R*K*4^q ≤ 6^q) :
    R*(2*f) ≤ 3^q*z := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^q by positivity)
  calc
    _ = 2*R*(f*2^q) := by ring
    _ ≤ 2*R*m := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ ht).trans fee)
    _ ≤ 2*R*(2*K*4^q*z) := Nat.mul_le_mul_left _ bound.le
    _ = 4*R*K*4^q*z := by ring
    _ ≤ 6^q*z := Nat.mul_le_mul_right _ easy
    _ = _ := by rw [show (6:ℕ)=3*2 by decide,mul_pow]; ring

lemma exclusion_margin (ht : 2^q ≤ t) (bound : m < 2*K*4^q*z)
    (fee : g*t ≤ m^2) (many : 4*K^2*N*8^q ≤ 9^q) (pos : 0 < N) :
    g*N < (3^q*z)^2 := by
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (2^q))
  calc
    _ = g*2^q*N := by ring
    _ ≤ m^2*N := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ ht).trans fee)
    _ < (2*K*4^q*z)^2*N := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left bound (by decide)) pos
    _ = 4*K^2*N*8^q*(2^q*z^2) := by
      rw [show (8:ℕ)^q = (2^q)^3 by rw [←pow_mul,Nat.mul_comm,pow_mul];rfl,
        show (4:ℕ)^q = (2^q)^2 by rw [←pow_mul,Nat.mul_comm,pow_mul];rfl]
      ring
    _ ≤ 9^q*(2^q*z^2) := Nat.mul_le_mul_right _ many
    _ = _ := by
      rw [show (9:ℕ)^q = (3^q)^2 by rw [←pow_mul,Nat.mul_comm,pow_mul];rfl]
      ring

structure Large (h R j t : ℕ) : Prop where
  time : 128 ≤ t
  seed : ∀ m : ℕ, 2^steps h t ≤ 2^rate h*m →
    factor h t^2*(2*tests h j (layers t))*R ≤ minWidth h R j (layers t) m
  easy : 4*R*price h R j*4^layers t ≤ 6^layers t
  many : 4*(price h R j)^2*(1+3*(pairCount h+1))*8^layers t ≤ 9^layers t

lemma eventually_large (hp : 0 < h) (hr : 0 < R) (j : ℕ) :
    ∀ᶠ t : ℕ in atTop, Large h R j t := by
  filter_upwards [eventually_ge_atTop 128,sufficient_seed hp hr j,
    layers_grow.eventually (faster (4*R*price h R j) 4 6 (by decide) (by decide)),
    layers_grow.eventually (faster (4*(price h R j)^2*(1+3*(pairCount h+1))) 8 9
      (by decide) (by decide))] with t ht s a b
  exact ⟨ht,s,a,b⟩

end
end MultiplicationBudget.SharpLimits
