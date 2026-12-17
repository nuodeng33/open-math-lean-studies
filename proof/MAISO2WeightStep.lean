module

public import MAISO2Median

@[expose] public section

/-! One comparison pointwise contraction. Same-side rivals keep their
ratios; opposite-side rivals contract by at least b²/6 in expectation. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace MAIS.O2.Radius
noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)] {Q I : Type} [Fintype I]
variable {ζ : ℝ} {n : ℕ} {g : Payoff Q K}


def boost (w : I → ℝ) (s : I → Prop) (b : ℝ) (j : I) :=
  if s j then (1+b)*w j else w j

omit [Fintype I] in
theorem boost_pos {b : ℝ} (hb : 0 < b) {w : I → ℝ}
    (hw : ∀ j, 0 < w j) (s : I → Prop) (j : I) : 0 < boost w s b j := by
  have := hw j
  unfold boost
  split <;> positivity

theorem ratio_drop {x y b p : ℝ} (hx : 0 ≤ x) (hy : 0 < y)
    (hb : 0 < b) (hp : 1/2+b/3 ≤ p) :
    (1-p)*((1+b)*x/y)+p*(x/((1+b)*y)) ≤ x/y-b^2/6*(x/y) := by
  have hv : (1-p)*(1+b)^2+p ≤ (1-b^2/6)*(1+b) := by
    linarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ b*(2+b) by positivity),
      show 0 ≤ b^3 by positivity]
  have hn := mul_le_mul_of_nonneg_right hv hx
  field_simp
  linarith only [hn]

def reliable (s : I → Prop) (i : I) (p b : ℝ) : Prop :=
  if s i then 1/2+b/3 ≤ p else 1/2+b/3 ≤ 1-p

variable [LinearOrder I]

def ratio (w : I → ℝ) (i : I) := rival w i / w i

theorem boost_bound (s : I → Prop) (i : I) {b p : ℝ} {w : I → ℝ}
    (hw : ∀ j, 0 < w j) (hb : 0 < b) (hp : reliable s i p b) :
    (1-p)*ratio (boost w (fun j => ¬s j) b) i + p*ratio (boost w s b) i ≤
      ratio w i - b^2/6*(crossMass w s i / w i) := by
  unfold ratio rival crossMass
  simp only [Finset.sum_div,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  refine Finset.sum_le_sum ?_
  intro j _
  by_cases he : j=i
  · subst j; simp
  simp only [if_neg he]
  unfold reliable at hp
  by_cases hi : s i <;> by_cases hj : s j
  · simp only [boost,hj,hi,not_true_eq_false,if_false,if_true,iff_self,zero_div,mul_zero,sub_zero]
    rw [mul_div_mul_left _ _ (show 1+b ≠ 0 by positivity)]
    linarith
  · rw [if_pos hi] at hp
    simpa [boost,hj,hi] using ratio_drop (hw j).le (hw i) hb hp
  · rw [if_neg hi] at hp
    have hh := ratio_drop (hw j).le (hw i) hb hp
    rw [sub_sub_cancel,add_comm] at hh
    simpa [boost,hj,hi] using hh
  · simp only [boost,hj,hi,not_false_eq_true,if_false,if_true,iff_self,zero_div,mul_zero,sub_zero]
    rw [mul_div_mul_left _ _ (show 1+b ≠ 0 by positivity)]
    linarith

#print axioms boost_bound

end
end MAIS.O2.Radius
