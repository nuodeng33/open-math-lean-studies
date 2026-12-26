module

public import CutRanks.Negligible

@[expose] public section
namespace MultiplicationBudget.CutRanks
open Polynomial
noncomputable section

open Filter AlgebraicBoundary ReverseBounds
open scoped Topology

/-- Optimized leading constant in the one-cut, separated-pivot argument. -/
def constant : ℝ := Real.sqrt (8/27)

lemma parameter {c : ℝ} (hc : c < constant) :
    ∃ a : ℝ, 0 < a ∧ 2*a ≤ 1 ∧ 6*a^2 < 1 ∧ c < (4/3)*a := by
  have hp : 0 < constant := by unfold constant; positivity
  obtain ⟨d,hd,hl⟩ := exists_between (max_lt hc hp)
  have hs : d^2 < 8/27 := (Real.lt_sqrt (le_of_lt ((le_max_right _ _).trans_lt hd))).mp hl
  exact ⟨3/4*d,by linarith [le_max_right c (0:ℝ)],by nlinarith [sq_nonneg (d-2/3)],
    by nlinarith,by linarith [le_max_left c (0:ℝ)]⟩

theorem independent_bound {c : ℝ} (hc : c < constant) :
    ∀ᶠ m : ℕ in atTop, ∀ b r, IndependentPoint b m r →
      (r:ℝ) < (m:ℝ)^2-c*m*Real.sqrt m := by
  obtain ⟨a,pa,small,fit,hd⟩ := parameter hc
  filter_upwards [fit_sqrt fit,eventually_gt_atTop 0,
    (negligible a).eventually (gt_mem_nhds (sub_pos.mpr hd))] with m good hm little
  intro b r hit
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have pos : 0 < (m:ℝ) := by positivity
  have hp : 0 < Real.sqrt m := by positivity
  have sr := Real.sq_sqrt pos.le
  have room : 2*(a*Real.sqrt m) ≤ m := by
    have le : Real.sqrt m ≤ m := Real.sqrt_le_iff.mpr ⟨pos.le,by nlinarith⟩
    linarith [mul_le_mul_of_nonneg_right small hp.le]
  have main := single_cut hit hm (by positivity : 0 ≤ a*Real.sqrt m) room good
  rw [cost_real,mul_pow,sr] at main
  have err := mul_lt_mul_of_pos_right ((div_lt_iff₀ hp).mp little) pos
  linarith only [main,room,err,m1]

theorem obstruction {c : ℝ} (hc : c < constant) :
    ∀ᶠ m : ℕ in atTop, ∀ r : ℕ, (m:ℝ)^2-c*m*Real.sqrt m ≤ r →
      ∃ q : MvPolynomial (Fin (r+1)) ℚ, q ≠ 0 ∧
        ∀ v ∈ exactOutputs m r, MvPolynomial.aeval v q = 0 := by
  filter_upwards [independent_bound hc] with m hm
  intro r high
  by_contra! rel
  apply high.not_gt
  apply hm (2^m) r
  apply point_of_noIdentity
  intro q van
  by_contra ne
  obtain ⟨v,hv,bad⟩ := rel q ne
  exact bad (van _ hv)

theorem boundaries {c : ℝ} (hc : c < constant) :
    ∀ᶠ m : ℕ in atTop, c*m*Real.sqrt m < (m:ℝ)^2 - D m ∧
      c*m*Real.sqrt m < (m:ℝ)^2 - d m := by
  filter_upwards [independent_bound hc] with m h
  have hr := h _ _ (point_at_D m)
  have le : (d m:ℝ) ≤ D m := by exact_mod_cast d_le_D m
  constructor <;> linarith

theorem half :
    ∀ᶠ m : ℕ in atTop, (m:ℝ)*Real.sqrt m/2 < (m:ℝ)^2 - d m := by
  have hc : (1:ℝ)/2 < constant := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  filter_upwards [boundaries hc] with m h
  linarith only [h.2]

end
end MultiplicationBudget.CutRanks
