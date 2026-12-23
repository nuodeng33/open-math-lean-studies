module

public import MinimumSample.Smallest

@[expose] public section
namespace MultiplicationBudget.MinimumSample
open FrequencyPacking DiscreteFourier Finset MeasureTheory
noncomputable section

open scoped BigOperators
variable {A : Type} [Fintype A] {x : A → ℕ} {w : ℕ → ℝ} {k n : ℕ} {t : ℝ}

lemma penalty {u : ℝ} (pos : 0 ≤ u) (hi : u ≤ 1) (tp : 0 ≤ t) (many : 16*t ≤ n) :
    ((2:ℝ)^(8*t*u))^2 * (1-u)^n ≤ 1 := by
  have exp : 1-u ≤ Real.exp (-u) := by
    linarith only [Real.add_one_le_exp (-u)]
  have high := pow_le_pow_left₀ (sub_nonneg.mpr hi) exp n
  apply (mul_le_mul_of_nonneg_left high (sq_nonneg _)).trans
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),←Real.exp_natCast_mul,←Real.exp_natCast_mul,
    ←Real.exp_add,Real.exp_le_one_iff]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos
    (by norm_num : (0:ℝ)<2)) (mul_nonneg tp pos),
    mul_le_mul_of_nonneg_right many pos]

def weight (t : ℝ) (x : A → ℕ) (z : ℕ) :=
  (2:ℝ)^(8*t*((prior x z:ℝ)/Fintype.card A))

theorem minimum_cost [NeZero n] [Nonempty A] (x : A → ℕ)
    (tp : 0 ≤ t) (many : 16*t ≤ n) :
    (𝔼 p : Fin n → A, weight t x (least x p)) ≤ 2 := by
  apply expected (least x) (weight t x) (fun z => by unfold weight;positivity)
  intro p
  rw [tail_least,complement,weight]
  exact penalty (by positivity) ((div_le_one (by positivity)).mpr
    (Nat.cast_le.mpr (prior_le ..))) tp many

end
end MultiplicationBudget.MinimumSample
