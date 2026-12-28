module

public import Packing.SmallBall

@[expose] public section
namespace MultiplicationBudget.Packing
open Polynomial CutRanks Variations
noncomputable section

namespace Scale

def rate (h : ℕ) := 16*h^2
def steps (h t : ℕ) := rate h * t
def spacing (h : ℕ) := 16*h+3
def height (h : ℕ) := 2^(16*h+1)
def count (h t : ℕ) := (h+1)*t
def budget (h : ℕ) := 8*height h^4*(h+1) + 12*rate h
def saving (h t : ℕ) := 2^(12*h*t)
def first (m h : ℕ) := m/h
def size (m h t : ℕ) := m/steps h t

variable {m h t L : ℕ}

lemma cost_pos (h : ℕ) : 0 < height h := by unfold height; positivity
lemma rate_pos (ph : 0 < h) : 0 < rate h := by unfold rate; positivity
lemma steps_pos (ph : 0 < h) (pt : 0 < t) : 0 < steps h t := Nat.mul_pos (rate_pos ph) pt
lemma count_pos (h : ℕ) (pt : 0 < t) : 0 < count h t := by unfold count; positivity

lemma gap (h : ℕ) : 4*height h = 2^spacing h := by
  rw [height,spacing,show 16*h+3=2+(16*h+1) by omega,pow_add (2:ℕ) 2,show (2:ℕ)^2=4 by decide]

lemma depth (enough : budget h*t ≤ L) :
    factorCost (height h)*count h t ≤ L ∧ 12*steps h t ≤ L := by
  have le : 8*height h^4*count h t + 12*steps h t = budget h*t := by
    unfold budget count steps
    ring
  refine ⟨?_,by omega⟩
  unfold factorCost
  exact_mod_cast (show 8*height h^4*count h t ≤ L by omega)

lemma spacing_fit (ph : 0 < h) :
    h*(count h t)*(spacing h+4) ≤ (h+2)*steps h t := by
  unfold count spacing steps rate
  have := Nat.mul_le_mul_right (h*t) (show 7 ≤ 9*h by omega)
  linarith only [this]

lemma growth (h : ℕ) (pt : 0 < t) :
    16*h ≤ 2^(4*h*t) := by
  have pow : ∀ n : ℕ, 16*n ≤ 2^(4*n) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl|pos
      · norm_num
      rw [Nat.mul_succ 4,pow_add]
      omega
  exact (pow h).trans (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ pt))

lemma height_mass (h t : ℕ) :
    height h ^ count h t = 2^count h t * 2^steps h t * saving h t * 2^(4*h*t) := by
  unfold height count steps rate saving
  rw [←pow_mul,←pow_add,←pow_add,←pow_add]
  congr 1
  ring

lemma many (ph : 0 < h) (pt : 0 < t) : 1+2*steps h t+12*h*t ≤ 4*steps h t := by
  unfold steps rate
  have le : h*t ≤ h^2*t := Nat.mul_le_mul_right _ (by nlinarith)
  nlinarith only [le,show 0 < h*t by positivity]

end Scale

end
end MultiplicationBudget.Packing
