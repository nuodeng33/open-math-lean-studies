module

public import LogRank.RolloverProtocol

/-! Translate an integer depth estimate to its asymptotic coefficient without positive slack. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rollover

open Finset Real
open scoped Classical
open Filter LogRankConjecture Refine
open Refine.All
variable {X Y : Type} {a b n k p q r : ℕ} {J : ℝ} {f : X → Y → Bool}

/-- The input threshold may depend on the two integer exponents. -/
theorem convert (ha : 4 ≤ a) (hb : 1 ≤ b) (p : ℕ)
    (hd : ∀ k s B : ℕ, p ≤ k → Parameters k s B →
      ∀ r, r+1 ≤ B^(a*k) → ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
        (commMatrix f).rank ≤ r → detCommComplexity f ≤ B^b) :
    ∀ᶠ r : ℕ in atTop, ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
      (commMatrix f).rank ≤ r →
      let J := 2+log ((r:ℝ)+1)
      (detCommComplexity f:ℝ)+1 ≤ exp ((b:ℝ)/√(2*(a:ℝ))*√(J * log J)) := by
  have hh : Tendsto (fun r : ℕ => log ((r:ℝ)+1)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_atTop_mono
      (fun r : ℕ => le_add_of_nonneg_right (a := (r:ℝ)) zero_le_one)
      tendsto_natCast_atTop_atTop)
  filter_upwards [hh.eventually (eventually_ge_atTop (exp (exp 129))),
    hh.eventually (eventually_ge_atTop 12000000),
    eventually_ge_atTop (power a (max 40 p))] with r hr hj hc
  intro X Y _ _ f hf J
  have hj' : 12000000 ≤ J := hj.trans (le_add_of_nonneg_left (by norm_num))
  obtain ⟨k,s,B,hk,h,he,hcost⟩ := params ha hb (le_max_left _ _) hc hj'
  have hd' : (detCommComplexity f:ℝ) ≤ (B:ℝ)^b := by
    exact_mod_cast hd k s B ((le_max_right _ _).trans hk) h r he X Y f hf
  have hJ : 1 ≤ J := by linarith only [hj']
  have hpos : 0 < 1 + log J := by have := log_nonneg hJ; positivity
  have h₀ := zero_lt_one.trans_le hJ
  have hu : 129 ≤ log (1+log J) := (le_log_iff_exp_le hpos).mpr
    (le_add_of_nonneg_of_le zero_le_one ((le_log_iff_exp_le h₀).mpr
      (hr.trans (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)))))
  apply ((add_le_add_left hd' 1).trans hcost).trans
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ h₀.le
  rw [shape,log_div h₀.ne' hpos.ne']
  linarith only [hu]

theorem leading :
    ∀ᶠ r : ℕ in atTop, ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
      (commMatrix f).rank ≤ r →
      let J := 2+log ((r:ℝ)+1)
      (detCommComplexity f:ℝ)+1 ≤ exp (4800 / √382 * √(J * log J)) := by
  have h := Rollover.convert (a := 191) (b := 4800) (by decide) (by decide) 4
    (fun _ _ _ hk h _ he _ _ _ _ _ hf => Ribbon.discrete h hk hf he)
  simpa only [Nat.cast_ofNat,show (2:ℝ)*191=382 by norm_num] using h

end LogRank.Rollover
