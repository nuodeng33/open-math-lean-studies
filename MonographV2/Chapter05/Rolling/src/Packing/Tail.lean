module

public import Packing.Scale

@[expose] public section
namespace MultiplicationBudget.Packing
open Polynomial CutRanks Variations
noncomputable section

namespace Scale

variable {m h t L : ℕ}

lemma under (ph : 0 < h) (pt : 0 < t) (cap : m ≤ 2^steps h t) :
    2*m^2*saving h t ≤ 2^(4*steps h t) := by
  calc
    _ ≤ 2*(2^steps h t)^2*saving h t :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap 2))
    _ = 2^(1+2*steps h t+12*h*t) := by
      rw [pow_add (2:ℕ) (1+2*steps h t),pow_add (2:ℕ) 1,pow_one,
        mul_comm 2 (steps h t),pow_mul,saving]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (many ph pt)

lemma error_small (ph : 0 < h) (pt : 0 < t) (cap : m ≤ 2^steps h t)
    (needed : 12*steps h t ≤ L) :
    (3/4:ℝ)^L*((m:ℝ)^2*saving h t) ≤ 1/2 := by
  have le : (3/4:ℝ)^L ≤ (1/2:ℝ)^(4*steps h t) := by
    calc
      _ ≤ (3/4:ℝ)^(3*(4*steps h t)) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = ((3/4:ℝ)^3)^(4*steps h t) := pow_mul ..
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have big : 2*(m:ℝ)^2*saving h t ≤ (2:ℝ)^(4*steps h t) := by exact_mod_cast under ph pt cap
  apply le_trans (mul_le_mul_of_nonneg_right le (by positivity))
  rw [div_pow,one_pow,div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [big]

lemma multiplicity (a : ℕ) (small : 2*a ≤ m) (pos : 0 < a) :
    m ≤ 2*a*(m/a) := by
  have lt := Nat.lt_mul_div_succ m pos
  have le := Nat.le_mul_of_pos_right a (show 0 < m/a from Nat.div_pos (by omega) pos)
  rw [Nat.mul_succ] at lt
  linarith only [lt,le]

lemma main_small (ph : 0 < h) (pt : 0 < t) (cap : m ≤ 2^steps h t)
    (large : 2*h ≤ m) :
    4*((1/(first m h:ℝ))*(2/(height h:ℝ))^count h t) * ((m:ℝ)^2*saving h t) ≤ 1/2 := by
  have size := multiplicity h large ph
  have enough : 8*m^2*saving h t*2^count h t ≤ first m h*height h^count h t := by
    rw [height_mass]
    have h₁ : 8*m ≤ first m h * 2^(4*h*t) := by
      have := Nat.mul_le_mul_left (m/h) (growth h pt)
      unfold first
      linarith only [this,size]
    have h₂ := Nat.mul_le_mul h₁ cap
    linarith only [Nat.mul_le_mul_right (saving h t*2^count h t) h₂]
  have fp : 0 < (first m h:ℝ) := by exact_mod_cast (show 0 < first m h from Nat.div_pos (by omega) ph)
  have hp : 0 < (height h:ℝ) := by exact_mod_cast cost_pos h
  have cast : 8*(m:ℝ)^2*saving h t*2^count h t ≤ (first m h:ℝ)*(height h:ℝ)^count h t := by
    exact_mod_cast enough
  rw [div_pow]
  field_simp
  linarith only [cast]

end Scale

end
end MultiplicationBudget.Packing
