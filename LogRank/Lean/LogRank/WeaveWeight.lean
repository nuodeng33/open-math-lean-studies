module

public import LogRank.WeaveSeries

/-! A crossing of order j pays the degree loss on either side at once. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Weave

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real BlockTilt
variable {s t c₀ d₀ ρ : ℝ}

/-- The normalized coefficient of a term with j extra crossings. -/
def weight (m n : ℕ) (t : ℝ) (j : ℕ) :=
  ((m+1).choose (m-j):ℝ) * n.choose j * (t^2)^j / (m+1:ℝ)

theorem weight_nn (m n : ℕ) (t : ℝ) (j : ℕ) : 0 ≤ weight m n t j := by
  unfold weight
  positivity

theorem weight_eq (hj : k ≤ m) :
    weight m n t k * (k+1:ℝ) = (m.choose k:ℝ)*n.choose k*(t^2)^k := by
  have hp := weigh_choose hj
  unfold weight
  rw [div_mul_eq_mul_div,div_eq_iff (by positivity)]
  linear_combination (n.choose k:ℝ)*(t^2)^k * hp

theorem weight_zero (m n : ℕ) (t : ℝ) : weight m n t 0 = 1 := by
  simpa using weight_eq (n := n) (t := t) (Nat.zero_le m)

def size (m n : ℕ) (t : ℝ) := (m+1:ℝ)*(n+1:ℝ)*t^2

theorem size_mono (hm : h ≤ m) (hn : k ≤ n) : size h k t ≤ size m n t := by
  unfold size
  gcongr

theorem weight_le (h : size m n t ≤ ρ) (hk : k ≤ m) :
    weight m n t k * (k+1:ℝ) ≤ ρ^k := by
  rw [weight_eq hk]
  apply le_trans _ (pow_le_pow_left₀ (show 0 ≤ size m n t by unfold size; positivity) h k)
  rw [size,mul_pow,mul_pow]
  refine mul_le_mul_of_nonneg_right
    (mul_le_mul ((cast_choose m k).trans ?_) ((cast_choose n k).trans ?_)
      (by positivity) (by positivity)) (by positivity)
  · gcongr; linarith
  gcongr; linarith

theorem payment {d : ℕ} (h : size m n t ≤ ρ) (hk : k ≤ m) (hd : k ≤ d) :
    weight m n t k * (d+1:ℝ) ≤ ρ^k * ((↑(d-k):ℝ)+1) := by
  apply (mul_le_mul_of_nonneg_left (weigh_space hd) (weight_nn m n t k)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (weight_le h hk) (by positivity)

end LogRank.Weave
