module

public import LogRank.BeyondTarget

/-! A restriction on the possible real exponents in the original assertion. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ParityGrid

open Finset Grid Signal FourTree LogRank.Positive
variable {n t m q N k u : ℕ} {X Y I : Type}


open Real Filter LogRankConjecture

def WitnessAt (C c : ℝ) :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
    (detCommComplexity f : ℝ) ≤ C * (Real.logb 2 (commMatrix f).rank)^c + C

theorem arbitrarily_large {C c : ℝ} (hC : 0 < C) (hc : 0 < c) (h : c < logb 2 3)
    (N : ℕ) :
    ∃ (X Y : Type) (_i : Fintype X) (_j : Fintype Y) (f : X → Y → Bool) (t : ℕ),
      Nonempty X ∧ Nonempty Y ∧ Even t ∧ N < t ∧ t ≤ (commMatrix f).rank ∧
      target C c (commMatrix f).rank < detCommComplexity f ∧
      target C c (commMatrix f).rank < debit f t := by
  obtain ⟨n,hn,hh⟩ := ((eventually_ge_atTop N).and (beyond hc h hC)).exists
  have ht : N < side n := by
    have hs : 2*(n+1) ≤ side n := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have h₁ : (side n : ℝ) ≤ (detCommComplexity (table n):ℝ) + 2 := by
    exact_mod_cast cost_lower n
  let _ : Nonempty (Fin (letters n)) := ⟨⟨0,letters_pos n⟩⟩
  refine ⟨Word n (letters n), Label n (letters n),inferInstance,inferInstance,table n,side n,
    inferInstance,inferInstance,side_even n,ht,(panel_ranks n).1,?_,?_⟩
  · exact hh.trans_le (sub_le_iff_le_add.mpr h₁)
  exact (hh.trans_le (sub_le_sub_left (by norm_num : (1:ℝ) ≤ 2) _)).trans_le (debit_ge n)

theorem necessary_exponent {C c : ℝ} (hC : 0 < C) (hc : 0 < c) (h : WitnessAt C c) :
    Real.logb 2 3 ≤ c := by
  by_contra! hf
  obtain ⟨X,Y,i,j,f,_,_,_,_,_,_,hl,_⟩ := arbitrarily_large hC hc hf 0
  exact hl.not_ge (h X Y f)

theorem claim_with_floor : Claim ↔
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, Real.logb 2 3 ≤ c ∧ WitnessAt C c := by
  constructor
  · rintro ⟨C,hC,c,hc,h⟩
    exact ⟨C,hC,c,necessary_exponent hC hc h,h⟩
  rintro ⟨C,hC,c,hc,h⟩
  exact ⟨C,hC,c,lt_of_lt_of_le (by norm_num : (0:ℝ) < 1)
    (exp_bounds.1.trans hc),h⟩

end LogRank.ParityGrid
