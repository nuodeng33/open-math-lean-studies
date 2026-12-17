module

public import MAISSelectionRadial
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section

/-! Exact softmax variance and monotonicity of the radial loss quotient. -/
open scoped BigOperators Topology
open Set MAIS.Decay MAIS.SelectionRadial

namespace MAIS.SelectionVariance

noncomputable section
variable {G I : Type*} [Group G] [Fintype G] [Fintype I]

def expSum (z : G → ℝ) (t : ℝ) : ℝ := ∑ c, Real.exp (t * z c)

def expFirst (z : G → ℝ) (t : ℝ) : ℝ := ∑ c, z c * Real.exp (t * z c)

def expSecond (z : G → ℝ) (t : ℝ) : ℝ := ∑ c, z c ^ 2 * Real.exp (t * z c)

def tiltedVariance (z : G → ℝ) (t : ℝ) : ℝ :=
  (∑ c, Real.exp (t * z c) * (z c - tiltedMean z t)^2) / expSum z t

theorem expSum_pos (z : G → ℝ) (t : ℝ) : 0 < expSum z t :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem hasDerivAt_expMul (z t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (s*z)) (z * Real.exp (t*z)) t := by
  have hlin : HasDerivAt (fun s : ℝ => s*z) z t := by
    simpa only [id_eq, one_mul] using (hasDerivAt_id t).mul_const z
  simpa only [mul_comm] using hlin.exp

omit [Group G] in
theorem hasDerivAt_expSum (z : G → ℝ) (t : ℝ) :
    HasDerivAt (expSum z) (expFirst z t) t :=
  HasDerivAt.fun_sum (u := Finset.univ) (fun c _ => hasDerivAt_expMul (z c) t)

omit [Group G] in
theorem hasDerivAt_expFirst (z : G → ℝ) (t : ℝ) :
    HasDerivAt (expFirst z) (expSecond z t) t := by
  have hh := HasDerivAt.fun_sum (u := Finset.univ) (fun c _ =>
    (hasDerivAt_expMul (z c) t).const_mul (z c))
  convert hh using 1
  · funext x
    rfl
  · simp [expSecond, pow_two, mul_assoc]

theorem tiltedVariance_nonneg (z : G → ℝ) (t : ℝ) : 0 ≤ tiltedVariance z t := by
  apply div_nonneg _ (expSum_pos z t).le
  exact Finset.sum_nonneg (fun c _ => mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))

theorem variance_formula (z : G → ℝ) (t : ℝ) :
    tiltedVariance z t = (expSecond z t * expSum z t - expFirst z t * expFirst z t) /
       (expSum z t)^2 := by
  have h : (∑ c, Real.exp (t * z c) * (z c - tiltedMean z t)^2) =
      expSecond z t - (2 * tiltedMean z t) * expFirst z t + (tiltedMean z t)^2 * expSum z t := by
    unfold expFirst expSecond expSum
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    ring
  unfold tiltedVariance
  rw [h]
  change (expSecond z t - (2 * (expFirst z t / expSum z t)) * expFirst z t +
    (expFirst z t / expSum z t)^2 * expSum z t) / expSum z t = _
  field_simp [(expSum_pos z t).ne']; ring

/-- The derivative of the action of softmax on its logit vector is a real variance. -/
theorem hasDerivAt_tiltedMean (z : G → ℝ) (t : ℝ) :
    HasDerivAt (tiltedMean z) (tiltedVariance z t) t := by
  rw [variance_formula]
  exact (hasDerivAt_expFirst z t).div (hasDerivAt_expSum z t) (expSum_pos z t).ne'

def tableVariance (p : Params I G) (t : ℝ) : ℝ :=
  tableMean (fun a b => tiltedVariance (rawLogits p a b) t)

theorem hasDerivAt_logitSlope (rate : ℝ) (p : Params I G) (t : ℝ) :
    HasDerivAt (logitSlope rate p) (tableVariance p t) t := by
  have hRows (a : G) := HasDerivAt.fun_sum (u := Finset.univ) (fun b _ =>
    (hasDerivAt_tiltedMean (rawLogits p a b) t).sub_const (rawLogits p a b (a*b)))
  have hTable := HasDerivAt.fun_sum (u := Finset.univ) (fun a _ => hRows a)
  have hh := (hTable.div_const ((Fintype.card G : ℝ)^2)).add_const (rate * normSq p)
  convert hh using 1 <;> rfl

theorem convexOn_logitScaleObjective (rate : ℝ) (p : Params I G) :
    ConvexOn ℝ univ (logitScaleObjective rate p.1 p.2.1 p.2.2) := by
  have hd (t : ℝ) := hasDerivAt_logitScale rate p t
  have hs (t : ℝ) := hasDerivAt_logitSlope rate p t
  apply convexOn_of_deriv2_nonneg' convex_univ
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
  · intro t _
    have he : deriv (logitScaleObjective rate p.1 p.2.1 p.2.2) = logitSlope rate p :=
      funext fun s => (hd s).deriv
    rw [he]
    exact (hs t).differentiableAt.differentiableWithinAt
  · intro t _
    change 0 ≤ deriv (deriv (logitScaleObjective rate p.1 p.2.1 p.2.2)) t
    have he : deriv (logitScaleObjective rate p.1 p.2.1 p.2.2) = logitSlope rate p :=
      funext fun s => (hd s).deriv
    rw [he, (hs t).deriv]
    exact div_nonneg (Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ =>
      tiltedVariance_nonneg (rawLogits p a b) t))) (sq_nonneg _)

def lossQuotient (rate : ℝ) (p : Params I G) (s : ℝ) : ℝ :=
  (logitScaleObjective rate p.1 p.2.1 p.2.2 s -
    logitScaleObjective rate p.1 p.2.1 p.2.2 0) / s

/-- The quotient of gain along the exact ray has nonnegative derivative at positive scale.
Using the penalized line adds a constant, so its derivative is also the unpenalized quotient's. -/
theorem lossQuotient_deriv_nonneg (rate : ℝ) (p : Params I G) {s : ℝ} (h : 0 < s) :
    0 ≤ deriv (lossQuotient rate p) s := by
  let F := logitScaleObjective rate p.1 p.2.1 p.2.2
  have hd : HasDerivAt F (logitSlope rate p s) s := hasDerivAt_logitScale rate p s
  have hq := (hd.sub_const (F 0)).div (hasDerivAt_id s) h.ne'
  have hs := (convexOn_logitScaleObjective rate p).slope_le_deriv (mem_univ 0) (mem_univ s) h
    hd.differentiableAt
  change (s - 0)⁻¹ * (F s - F 0) ≤ deriv F s at hs
  rw [sub_zero, hd.deriv, ← div_eq_inv_mul] at hs
  have hn := (div_le_iff₀ h).1 hs
  change 0 ≤ deriv ((fun x => F x - F 0) / id) s
  rw [hq.deriv]
  exact div_nonneg (by simpa only [id_eq, mul_one] using sub_nonneg.mpr hn) (sq_nonneg _)

#print axioms hasDerivAt_tiltedMean
#print axioms convexOn_logitScaleObjective
#print axioms lossQuotient_deriv_nonneg

end
end MAIS.SelectionVariance
