module

public import ActivationBudget.RemoteDecay
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section
namespace MultiplicationBudget.ActivationBudget
open Finset WeightedActivation
noncomputable section

def logTwo (L : ℝ) : ℝ := Real.log L / Real.log 2

lemma logTwo_ge_log {L : ℝ} (hL : 1 ≤ L) : Real.log L ≤ logTwo L := by
  have h0 : 0 < Real.log 2 := by linarith [log_two_bounds.1]
  have hn : 0 ≤ Real.log L := Real.log_nonneg hL
  unfold logTwo
  exact (le_div_iff₀ h0).mpr (by nlinarith [mul_le_mul_of_nonneg_left log_two_bounds.2.le hn])

lemma logTwo_ge_one {L : ℝ} (hL : 2 ≤ L) : 1 ≤ logTwo L := by
  have h0 : 0 < Real.log 2 := by linarith [log_two_bounds.1]
  unfold logTwo
  exact (le_div_iff₀ h0).mpr (by simpa using Real.log_le_log (by norm_num : (0:ℝ) < 2) hL)

lemma weighted_jensen (I : Finset ℕ) (w L : ℕ → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hw1 : ∑ i ∈ I, w i = 1)
    (hL : ∀ i ∈ I, 0 < L i) :
    Real.exp (∑ i ∈ I, w i * (-300*Real.log (L i))) ≤
      ∑ i ∈ I, w i * (L i)^(-300:ℝ) := by
  have h := ConvexOn.map_sum_le convexOn_exp (t:=I) (w:=w)
    (p:=fun i => -300*Real.log (L i)) hw hw1 (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at h
  refine h.trans_eq ?_
  apply sum_congr rfl
  intro i hi
  rw [Real.rpow_def_of_pos (hL i hi)]
  congr 2
  ring

theorem thick_bucket (I : Finset ℕ) (L m : ℕ → ℝ) (K B r : ℝ)
    (hK : 0 < K) (hB : K/200 ≤ B)
    (hm : ∀ i ∈ I, 0 ≤ m i) (hmSum : ∑ i ∈ I, m i = B)
    (hL : ∀ i ∈ I, 2 ≤ L i)
    (hr : (65536/K)*(∑ i ∈ I, m i * logTwo (L i)) ≤ r) :
    Real.exp (-r) ≤ ∑ i ∈ I, (m i/B) * (L i)^(-300:ℝ) := by
  have hBp : 0 < B := by linarith
  let w : ℕ → ℝ := fun i => m i / B
  have hw : ∀ i ∈ I, 0 ≤ w i := fun i hi => div_nonneg (hm i hi) hBp.le
  have hw1 : ∑ i ∈ I, w i = 1 := by
    simp only [w,← sum_div,hmSum,div_self hBp.ne']
  have hj := weighted_jensen I w L hw hw1 (fun i hi => by linarith [hL i hi])
  have hmono : ∑ i ∈ I, m i * Real.log (L i) ≤ ∑ i ∈ I, m i * logTwo (L i) :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (logTwo_ge_log (by linarith [hL i hi])) (hm i hi)
  have hn : 0 ≤ ∑ i ∈ I, m i * Real.log (L i) :=
    sum_nonneg fun i hi => mul_nonneg (hm i hi) (Real.log_nonneg (by linarith [hL i hi]))
  have hconst : 300/B ≤ 65536/K := by
    apply (div_le_div_iff₀ hBp hK).mpr
    linarith
  have hrate := (mul_le_mul_of_nonneg_right hconst hn).trans
    ((mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ (65536:ℝ)/K)).trans hr)
  have heq : (∑ i ∈ I, w i * (-300 * Real.log (L i))) =
      -(300/B)*(∑ i ∈ I, m i * Real.log (L i)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    dsimp [w]
    ring
  exact (Real.exp_le_exp.mpr (by rw [heq]; linarith)).trans hj

end
end MultiplicationBudget.ActivationBudget
