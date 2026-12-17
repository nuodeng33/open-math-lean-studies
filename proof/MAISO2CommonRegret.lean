module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# O2 common regret and diameter

This file proves the exact shared-policy minimax formula for two conflicting
scalar advantages and the deterministic center calculation on a real interval.
-/

namespace MAIS.O2

/-- Regret when the optimal action is 0 with gap a or 1 with gap b. -/
def worstRegret (a b p : ℝ) : ℝ := max (a * p) (b * (1 - p))

/-- Balancing the two affine regrets minimizes their maximum. -/
theorem commonRegret_exact {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∃ p ∈ Set.Icc (0 : ℝ) 1, worstRegret a b p = a * b / (a + b)) ∧
      ∀ p : ℝ, a * b / (a + b) ≤ worstRegret a b p := by
  have hs : 0 < a + b := add_pos ha hb
  let p₀ := b / (a + b)
  have he₁ : a * p₀ = a * b / (a + b) := by
    dsimp [p₀]
    ring
  have he₂ : b * (1 - p₀) = a * b / (a + b) := by
    dsimp [p₀]
    field_simp [hs.ne']
    ring
  constructor
  · refine ⟨p₀, ⟨div_nonneg hb.le hs.le, (div_le_one hs).2 (by linarith)⟩, ?_⟩
    simp [worstRegret, he₁, he₂]
  · intro p
    rcases le_total p₀ p with h | h
    · exact he₁ ▸ le_trans (mul_le_mul_of_nonneg_left h ha.le) (le_max_left _ _)
    · exact he₂ ▸ le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left h 1) hb.le)
        (le_max_right _ _)

/-- If the sum of opposite advantages is at most twice the largest scalar gap,
balancing costs at most one quarter of that sum. -/
theorem commonRegret_le_quarter {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * b / (a + b) ≤ (a + b) / 4 := by
  apply (div_le_iff₀ (add_pos ha hb)).2
  nlinarith [sq_nonneg (a - b)]

/-- Both endpoints cannot be estimated within less than half their separation. -/
theorem halfDiameter_le_endpointError (lo hi x : ℝ) :
    (hi - lo) / 2 ≤ max |x - lo| |x - hi| := by
  have h₁ := le_trans (le_abs_self (x - lo)) (le_max_left |x - lo| |x - hi|)
  have h₂ := le_trans (neg_le_abs (x - hi)) (le_max_right |x - lo| |x - hi|)
  linarith

/-- The midpoint attains the half-diameter bound on the complete interval. -/
theorem midpoint_error_le_halfDiameter {lo hi θ : ℝ} (hlo : lo ≤ θ) (hhi : θ ≤ hi) :
    |(lo + hi) / 2 - θ| ≤ (hi - lo) / 2 := by
  rw [abs_le]
  constructor <;> linarith

/-- Concrete separation between pairwise diameter and midpoint risk in O2. -/
theorem scalar_example_gap :
    (∀ θ ∈ Set.Icc (3 / 8 : ℝ) (5 / 8), |(1 / 2 : ℝ) - θ| ≤ 1 / 8) ∧
      (1 / 8 : ℝ) ≤ 3 / 16 ∧ (3 / 16 : ℝ) < 5 / 8 - 3 / 8 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  intro θ hθ
  rw [abs_le]
  constructor <;> linarith [hθ.1, hθ.2]

/-- Regret of an action-one probability at the signed utility gap. -/
def scalarRegret (gap p : ℝ) : ℝ := max 0 gap - p * gap

private theorem sharedPolicy_opposite {x y : ℝ} (hx : x < 0) (hy : 0 ≤ y)
    (h : y - x ≤ 1 / 2) :
    ∃ p ∈ Set.Icc (0 : ℝ) 1, scalarRegret x p ≤ 1 / 8 ∧ scalarRegret y p ≤ 1 / 8 := by
  rcases eq_or_lt_of_le hy with h0 | hp
  · subst y
    exact ⟨0, by norm_num, by simp [scalarRegret, max_eq_left hx.le],
      by norm_num [scalarRegret]⟩
  have hnx : 0 < -x := neg_pos.mpr hx
  obtain ⟨p, hpI, he⟩ := (commonRegret_exact hnx hp).1
  have hbound : worstRegret (-x) y p ≤ 1 / 8 := by
    rw [he]
    exact (commonRegret_le_quarter hnx hp).trans (by linarith)
  refine ⟨p, hpI, ?_, ?_⟩
  · have hmax := (le_max_left (-x * p) (y * (1 - p))).trans hbound
    rw [scalarRegret, max_eq_left hx.le]
    linarith
  · have hmax := (le_max_right (-x * p) (y * (1 - p))).trans hbound
    rw [scalarRegret, max_eq_right hy]
    linarith

/-- Gaps differing by at most one half admit a common policy at regret 1/8. -/
theorem sharedPolicy_of_gap_distance {x y : ℝ} (h : |x - y| ≤ 1 / 2) :
    ∃ p ∈ Set.Icc (0 : ℝ) 1, scalarRegret x p ≤ 1 / 8 ∧ scalarRegret y p ≤ 1 / 8 := by
  rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
  · exact ⟨1, by norm_num, by simp [scalarRegret, max_eq_right hx],
      by simp [scalarRegret, max_eq_right hy]⟩
  · obtain ⟨p, hp, hy', hx'⟩ := sharedPolicy_opposite hy hx ((abs_le.mp h).2)
    exact ⟨p, hp, hx', hy'⟩
  · exact sharedPolicy_opposite hx hy (by linarith [(abs_le.mp h).1])
  · exact ⟨0, by norm_num, by simp [scalarRegret, max_eq_left hx.le],
      by simp [scalarRegret, max_eq_left hy.le]⟩

/-- The affine gap of an allowed scalar mixture shares a policy between the
endpoint tables 3/8 and 5/8 at regret at most 1/8. -/
theorem scalar_margin_endpoints (A C : ℝ) (hA : |A| ≤ 1) :
    ∃ p ∈ Set.Icc (0 : ℝ) 1,
      scalarRegret (A * (2 * (3 / 8 : ℝ) - 1) + C) p ≤ 1 / 8 ∧
        scalarRegret (A * (2 * (5 / 8 : ℝ) - 1) + C) p ≤ 1 / 8 := by
  apply sharedPolicy_of_gap_distance
  rw [show A * (2 * (3 / 8 : ℝ) - 1) + C - (A * (2 * (5 / 8 : ℝ) - 1) + C) =
    (- (1 / 2 : ℝ)) * A by ring, abs_mul]
  norm_num
  linarith

#print axioms scalar_margin_endpoints
#print axioms commonRegret_exact
#print axioms commonRegret_le_quarter
#print axioms halfDiameter_le_endpointError
#print axioms midpoint_error_le_halfDiameter
#print axioms scalar_example_gap

end MAIS.O2
