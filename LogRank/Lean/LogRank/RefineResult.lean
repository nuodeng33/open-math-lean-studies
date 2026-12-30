module

public import LogRank.RefineAll
public import LogRank.RefineRate
public import LogRank.RefineDiscrete

/-! Uniform and asymptotic improvements for the unrestricted deterministic protocol tree. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Refine

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend
variable {X Y Z V I : Type} {a b c d j k m n p q r s t u v B C G K : ℕ} {f : X → Y → Bool}
set_option exponentiation.threshold 74000

open Filter

/-- Turn the real parameter bounds into an inequality on the original
minimum tree depth, with the estimate uniform over both input types. -/
theorem outcome [Fintype X] [Fintype Y] (hf : (commMatrix f).rank ≤ r) {A : ℝ}
    (ha : 2+log ((r:ℝ)+1) ≤ A ∨ ∃ k s B : ℕ, Parameters k s B ∧
      r+1 ≤ B^(2878*k) ∧ (B:ℝ)^72000+1 ≤ exp A) :
    (detCommComplexity f:ℝ)+1 ≤ exp A := by
  rcases ha with hh|⟨k,s,B,h,hr,he⟩
  · have hu : (detCommComplexity f:ℝ) ≤ r+1 := by
      exact_mod_cast (Asym.direct hf).computes.cost_le
    have hp : 0 < (r:ℝ)+1 := by positivity
    have hx : (2:ℝ)*((r:ℝ)+1) ≤ exp A := by
      apply le_trans _ (exp_le_exp.mpr hh)
      rw [exp_add,exp_log hp]
      exact mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp (2:ℝ)]) hp.le
    linarith only [hu,hx,Nat.cast_nonneg (α:=ℝ) r]
  have hu : (detCommComplexity f:ℝ) ≤ (B:ℝ)^72000 := by exact_mod_cast discrete h hf hr
  exact (add_le_add_left hu 1).trans he

theorem uniform [Fintype X] [Fintype Y] (hf : (commMatrix f).rank ≤ r) :
    let J := 2+log ((r:ℝ)+1)
    (detCommComplexity f:ℝ)+1 ≤ exp (2633*√(J*log J)) :=
  outcome hf (all_parameters r)

theorem eventual {L : ℝ} (hL : 72000 / √5756 < L) :
    ∀ᶠ r : ℕ in atTop, ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
      (commMatrix f).rank ≤ r →
      let J := 2+log ((r:ℝ)+1)
      (detCommComplexity f:ℝ)+1 ≤ exp (L*√(J*log J)) := by
  filter_upwards [eventually_parameters_of_lt hL] with r h
  intro X Y _ _ f hf
  exact outcome hf (Or.inr h)

end LogRank.Refine
