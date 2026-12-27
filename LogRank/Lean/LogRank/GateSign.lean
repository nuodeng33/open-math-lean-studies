module

public import LogRank.FixedClique

/-! A four-input Boolean gate of real degree two. Its multilinear
extension on mean signs has a contraction with factor three. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FourTree

open Finset Grid Signal LogRank.Positive
variable {n t m q N k : ℕ}

def gate (a b c d : Bool) : Bool := if a=c then decide (a=b) else decide (c=d)

def mix (a b c d : ℝ) := (a*b + b*c + c*d - d*a)/2

theorem gate_sign (a b c d : Bool) :
    sign (gate a b c d) = mix (sign a) (sign b) (sign c) (sign d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [gate,sign,mix]

def Legal (a b c d : ℝ) := 3*|mix a b c d| ≤ |a|+|b|+|c|+|d|

def corner (x : ℝ) := x=0 ∨ x=1 ∨ x= -1

theorem corner_neg {x : ℝ} (h : corner x) : corner (-x) := by
  rcases h with rfl|rfl|rfl <;> norm_num [corner]

theorem rotate (a b c d : ℝ) : Legal a b c d ↔ Legal b c d (-a) := by
  have he : mix b c d (-a) = mix a b c d := by unfold mix; ring
  rw [Legal,Legal,he,abs_neg]
  rw [show |b|+|c|+|d|+|a| = |a|+|b|+|c|+|d| by ring]

theorem extend_one {a b c d : ℝ} (ha : |a| ≤ 1)
    (h : ∀ z, corner z → Legal z b c d) : Legal a b c d := by
  let u : ℝ := if a < 0 then -1 else 1
  have hu : corner u := by unfold u; split <;> norm_num [corner]
  have hv : |u| = 1 := by unfold u; split <;> norm_num
  have hx : |a| * u=a := by
    unfold u
    split
    next hl => rw [abs_of_neg hl]; ring
    next hl => rw [abs_of_nonneg (le_of_not_gt hl),mul_one]
  have he : mix a b c d = |a| * mix u b c d+(1-|a|)*mix 0 b c d := by
    unfold mix
    linear_combination (d/2-b/2)*hx
  have hz := h 0 (Or.inl rfl)
  have ht := h u hu
  unfold Legal at ht hz ⊢
  rw [hv] at ht
  rw [abs_zero] at hz
  rw [he]
  have hi := abs_add_le (|a| * mix u b c d) ((1-|a|)*mix 0 b c d)
  rw [abs_mul,abs_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr ha)] at hi
  nlinarith only [hi,mul_le_mul_of_nonneg_left ht (abs_nonneg a),
    mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr ha)]

end LogRank.FourTree
