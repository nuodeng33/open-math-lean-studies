module

public import ReverseBounds.Capped

@[expose] public section

namespace MultiplicationBudget.ReverseBounds
open Polynomial
noncomputable section


open Filter SecondTerm AlgebraicBoundary Asymptotics

/-- The three versions of the degree-capped problem have the same
two terms. The lower endpoint is evaluated exactly, with all raw
multiplications below the constructed cap. -/
theorem capped_interval :
    ∀ᶠ m : ℕ in atTop, (m:ℝ)^2-expansion m-49*scale m ≤ cappedAll m ∧
      (cappedD m:ℝ) ≤ (m:ℝ)^2-expansion m+5*scale m := by
  filter_upwards [TaperedConstruction.capped_through,TaperedConstruction.expansion_error,
    large_eventually,eventually_ge_atTop 3] with m h e l hm
  obtain ⟨r,hr,_,cover⟩ := h
  have lo : (r:ℝ) ≤ cappedAll m := by exact_mod_cast (cappedAll_greatest m).2 cover
  have hi := (capped_order m).2.2.2.trans (FiveUpper.D_lt_square hm).le
  exact ⟨by linarith only [lo,hr,e],l.upper_one hi (point_of_no_relation (cappedD_greatest m).1)⟩

def TwoTerms (a : ℕ → ℕ) : Prop :=
  (fun m : ℕ => (m:ℝ)^2 - a m - expansion m) =O[atTop] scale

def FractionTerms (a : ℕ → ℕ) : Prop :=
  (fun m : ℕ => (m:ℝ)^2 - a m - leading m) =O[atTop] scale

theorem interval_asymptotic (a : ℕ → ℕ)
    (lo : ∀ᶠ m : ℕ in atTop, cappedAll m ≤ a m)
    (hi : ∀ᶠ m : ℕ in atTop, a m ≤ cappedD m) : TwoTerms a ∧ FractionTerms a := by
  have hb : TwoTerms a := by
    unfold TwoTerms
    apply isBigO_iff.mpr
    refine ⟨49,?_⟩
    filter_upwards [capped_interval,lo,hi] with m h h₁ h₂
    have le : (cappedAll m:ℝ) ≤ a m := by exact_mod_cast h₁
    have ge : (a m:ℝ) ≤ cappedD m := by exact_mod_cast h₂
    have pos : 0 ≤ scale m := by unfold scale;positivity
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg pos]
    exact abs_le.mpr ⟨by linarith only [h.2,ge,pos],by linarith only [h.1,le]⟩
  refine ⟨hb,?_⟩
  unfold FractionTerms
  unfold TwoTerms at hb
  convert hb.sub truncation_error using 1
  funext m
  ring

theorem capped_two_term :
    (TwoTerms cappedAll ∧ FractionTerms cappedAll) ∧
    (TwoTerms cappedReal ∧ FractionTerms cappedReal) ∧
    (TwoTerms cappedD ∧ FractionTerms cappedD) := by
  have ac := Eventually.of_forall (f := atTop) (fun m => (capped_order m).1)
  have cd := Eventually.of_forall (f := atTop) (fun m => (capped_order m).2.1)
  have ad := (ac.and cd).mono (fun _ h => h.1.trans h.2)
  exact ⟨interval_asymptotic _ (Eventually.of_forall (fun _ => le_rfl)) ad,
    interval_asymptotic _ ac cd,
    interval_asymptotic _ ad (Eventually.of_forall (fun _ => le_rfl))⟩

theorem capped_gap :
    ∀ᶠ m : ℕ in atTop, (cappedD m:ℝ) - cappedAll m ≤ 54*scale m := by
  filter_upwards [capped_interval] with m h
  linarith [h.1,h.2]

end
end MultiplicationBudget.ReverseBounds
