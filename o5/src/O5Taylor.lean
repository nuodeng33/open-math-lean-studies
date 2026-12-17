module

public import O5Persistent
public import MAISSelectionVariance
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-! Explicit Taylor bound used in the positive Gaussian mass estimate (O5 §3). -/
open Real Set MAIS.Decay MAIS.SelectionRadial MAIS.SelectionVariance
open MAIS.SelectionNormalizedFlow MAIS.SelectionPositiveBarrier
namespace MAIS.SelectionGaussianQuantitative
noncomputable section
variable {I G : Type*} [Fintype I] [Fintype G] [Group G]

theorem tiltedVariance_le_one (z : G → ℝ) (t : ℝ) (hz : ∀ c, |z c| ≤ 1) :
    tiltedVariance z t ≤ 1 := by
  have hZ : 0 < expSum z t := Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty
  have hF : HasDerivAt (tiltedMean z)
      ((expSecond z t*expSum z t-expFirst z t*expFirst z t)/(expSum z t)^2) t :=
    (hasDerivAt_expFirst z t).div (hasDerivAt_expSum z t) hZ.ne'
  have he := (hasDerivAt_tiltedMean z t).unique hF
  have h2 : expSecond z t ≤ expSum z t := by
    unfold expSecond expSum
    apply Finset.sum_le_sum
    intro j _
    nth_rw 2 [← one_mul (exp (t * z j))]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    rw [← sq_abs (z j), ← one_pow 2]
    exact pow_le_pow_left₀ (abs_nonneg _) (hz j) 2
  rw [he,div_le_iff₀ (pow_pos hZ _)]
  linarith only [mul_le_mul_of_nonneg_right h2 hZ.le,sq_nonneg (expFirst z t)]

theorem tableVariance_le_one (p : Params I G) (t : ℝ) (hp : normSq p = 1) :
    tableVariance p t ≤ 1 := by
  unfold tableVariance tableMean
  rw [div_le_iff₀ (by positivity : (0:ℝ) < (Fintype.card G : ℝ)^2),one_mul]
  have h : ∑ a : G, ∑ b : G, tiltedVariance (rawLogits p a b) t ≤ ∑ _ : G, ∑ _ : G, (1:ℝ) :=
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
      tiltedVariance_le_one _ _ (fun c => (logit_bound_sharp p a b c).trans hp.le)
  exact h.trans_eq (by simp [pow_two])

theorem scaled_taylor_upper (rate : ℝ) (p : Params I G) (hp : normSq p = 1)
    {s : ℝ} (hs : 0 ≤ s) :
    logitScaleObjective rate p.1 p.2.1 p.2.2 s ≤
      log (Fintype.card G : ℝ) +
      s*(rate - networkCorrelation p.1 p.2.1 p.2.2) + s^2/2 := by
  let b := logitSlope rate p 0
  have hr : Monotone (fun t : ℝ => t-logitSlope rate p t) := by
    apply monotone_of_deriv_nonneg
    · intro t
      exact ((hasDerivAt_id' t).sub (MAIS.SelectionVariance.hasDerivAt_logitSlope rate p t)).differentiableAt
    · intro t
      have he : HasDerivAt (fun s : ℝ => s - logitSlope rate p s) (1 - tableVariance p t) t :=
        (hasDerivAt_id' t).sub (MAIS.SelectionVariance.hasDerivAt_logitSlope rate p t)
      rw [he.deriv]
      linarith [tableVariance_le_one p t hp]
  let F := logitScaleObjective rate p.1 p.2.1 p.2.2
  let H (t : ℝ) := b*t + t^2/2 - F t
  have hD (t : ℝ) : HasDerivAt H (b+t-logitSlope rate p t) t := by
    convert (((hasDerivAt_id' t).const_mul b).add (((hasDerivAt_id' t).pow 2).div_const 2)).sub
      (MAIS.SelectionRadial.hasDerivAt_logitScale rate p t) using 1; ring
  have Hmono : MonotoneOn H (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun t _ => (hD t).continuousAt.continuousWithinAt
    · exact fun t _ => (hD t).differentiableAt.differentiableWithinAt
    intro t ht
    rw [(hD t).deriv]
    have ht' : 0 ≤ t := (interior_subset ht : t ∈ Ici 0)
    have h := hr ht'
    dsimp only [b]
    linarith
  have h := Hmono (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) hs hs
  have he := (MAIS.SelectionRadial.hasDerivAt_logitScale rate p 0).unique
    (hasDerivAt_logitScaleObjective rate p.1 p.2.1 p.2.2)
  have h0 : F 0 = log (Fintype.card G : ℝ) := by
    rw [show F 0 = _ from logitScaleObjective_zero rate p.1 p.2.1 p.2.2,decayObjective_zero]
  dsimp only [H,b] at h
  rw [he,← show normSq p = networkSqNorm p.1 p.2.1 p.2.2 from rfl,hp,mul_one,h0] at h
  dsimp [F] at h
  linarith

end
end MAIS.SelectionGaussianQuantitative
#print axioms MAIS.SelectionGaussianQuantitative.scaled_taylor_upper
