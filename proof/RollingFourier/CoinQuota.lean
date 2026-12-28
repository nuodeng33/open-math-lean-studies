module
public import RollingFourier.TrialProcess
public import RollingFourier.Quota

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open MeasureTheory ProbabilityTheory Finset
noncomputable section

/-- Exact lower tail for all candidate trial coins. When α*G'=2W,
the event of fewer than 3W/2 successful coins is contained in a one-sided
deviation of W/2, independently of the later stopping time. -/
theorem coin_quota_tail (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (N W : ℕ) (hN : 0 < N) (hα : α*(N:ℝ)=2*W) :
    (Measure.pi (fun _ : Fin N => (trialPMF α hα0 hα1).toMeasure)).real
      {ω | (∑ i, coinValue (ω i)) ≤ 3*(W:ℝ)/2} ≤
      Real.exp (-(W:ℝ)^2/(8*(N:ℝ))) := by
  let p := trialPMF α hα0 hα1
  let μ := Measure.pi (fun _ : Fin N => p.toMeasure)
  have hmean : (∫ b, -coinValue b ∂p.toMeasure) = -α := by
    dsimp [p,trialPMF]
    rw [law_integral]
    simp [trialWeight,coinValue]
  have H := iid_centered_tail p (fun b => -coinValue b) N
    (fun b => by cases b <;> norm_num [coinValue]) ((W:ℝ)/2) (by positivity)
  rw [hmean] at H
  have hsub : {ω : Fin N → Bool | (∑ i, coinValue (ω i)) ≤ 3*(W:ℝ)/2} ⊆
      {ω | (W:ℝ)/2 ≤ ∑ i, (-coinValue (ω i)-(-α))} := by
    intro ω hω
    change ∑ i, coinValue (ω i) ≤ 3 * (W:ℝ) / 2 at hω
    change _ ≤ _
    have H : (∑ i, (-coinValue (ω i)-(-α))) = -(∑ i, coinValue (ω i)) + (N:ℝ)*α := by
      simp_rw [sub_neg_eq_add]
      rw [sum_add_distrib,sum_neg_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [H,mul_comm (N:ℝ) α,hα]
    exact by linarith
  refine (measureReal_mono hsub (measure_ne_top μ _)).trans (H.trans_eq ?_)
  congr 1
  field_simp
  ring

end
end MultiplicationBudget.RollingFourier
