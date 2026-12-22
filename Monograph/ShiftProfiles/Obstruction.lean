module

public import ShiftProfiles.Profit

@[expose] public section
namespace MultiplicationBudget.ShiftProfiles
open Polynomial CutRanks Variations
noncomputable section

open SecondTerm Filter Topology ReverseBounds AlgebraicBoundary

variable {c : ℝ}

theorem independent_upper (hc : c < 1/2) :
    ∀ᶠ m : ℕ in atTop, ∀ b r : ℕ, IndependentPoint b m r →
      (r:ℝ) < (m:ℝ)^2-c*(m:ℝ)^2/T m := by
  obtain ⟨γ,C,β,δ,l,j,h⟩ := choose hc
  have error : Tendsto (fun m : ℕ => ((l:ℝ)+5)*(T m / m)) atTop (𝓝 0) := by
    simpa only [pow_one,mul_zero] using
      (BudgetAsymptotics.Segment.negligible_power 1).const_mul ((l:ℝ)+5)
  filter_upwards [frames h,error.eventually (gt_mem_nhds (sub_pos.mpr h.win))]
    with m fm small
  obtain ⟨x,f⟩ := fm
  intro b r hit
  by_contra! near
  have key := profit_bound f h hc hit near
  rw [cost_real] at key
  have ht := f.pos
  have mp : 0 < (m:ℝ) := by linarith only [f.m_large]
  rw [←mul_div_assoc,div_lt_iff₀ mp] at small
  have gap : ((l:ℝ)+5)*m < (profit γ l-c)*((m:ℝ)^2/T m) := by
    rw [←mul_div_assoc,lt_div_iff₀ ht]
    linarith only [mul_lt_mul_of_pos_right small mp]
  rw [mul_div_assoc] at near
  linarith only [near,gap,key,f.m_large]

theorem obstruction (hc : c < 1/2) :
    ∀ᶠ m : ℕ in atTop, ∀ r : ℕ, (m:ℝ)^2-c*(m:ℝ)^2/T m ≤ r →
      ∃ q : MvPolynomial (Fin (r+1)) ℚ, q ≠ 0 ∧
        ∀ v ∈ exactOutputs m r, MvPolynomial.aeval v q = 0 := by
  filter_upwards [ShiftProfiles.independent_upper hc] with m upper
  intro r high
  by_contra! rel
  apply high.not_gt
  apply upper (2^m) r
  apply point_of_noIdentity
  intro q van
  by_contra ne
  obtain ⟨v,hv,bad⟩ := rel q ne
  exact bad (van _ hv)

theorem deficit_lower (hc : c < 1/2) :
    ∀ᶠ m : ℕ in atTop, c*(m:ℝ)^2/T m < (m:ℝ)^2-D m ∧
      c*(m:ℝ)^2/T m < SecondTerm.deficit m := by
  filter_upwards [ShiftProfiles.independent_upper hc] with m h
  have top := h _ _ (point_at_D m)
  have le : (d m:ℝ) ≤ D m := by exact_mod_cast d_le_D m
  unfold SecondTerm.deficit
  constructor <;> linarith only [top,le]

end
end MultiplicationBudget.ShiftProfiles
