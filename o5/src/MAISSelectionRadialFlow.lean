module

public import MAISSelectionEnergy
public import MAISSelectionVariance

@[expose] public section

/-! Physical-time radial equation for the actual finite ReLU Clarke flow. -/
open scoped BigOperators Topology
open Filter MeasureTheory MAIS.Decay MAIS.SelectionRadial MAIS.SelectionEnergy MAIS.SelectionVariance

namespace MAIS.SelectionRadialFlow

noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [Group G]

omit [Group G] in
private def coord (i : I) (a : G) : (I → G → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : G => ℝ) a).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => G → ℝ) i)

omit [Group G] in
theorem dot_coordinates (v p : Params I G) : euclideanCovector v p =
    ∑ i, ((∑ a, v.1 i a * p.1 i a) + (∑ a, v.2.1 i a * p.2.1 i a) +
          ∑ a, v.2.2 i a * p.2.2 i a) := by
  unfold euclideanCovector
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  rfl

omit [Group G] in
theorem hasDerivAt_normSq {x : ℝ → Params I G} {v : Params I G} {t : ℝ}
    (h : HasDerivAt x v t) :
    HasDerivAt (fun s => normSq (x s)) (2 * euclideanCovector v (x t)) t := by
  have h1 (i : I) (a : G) : HasDerivAt (fun s => ((x s).1 i a)^2)
      (2 * (v.1 i a * (x t).1 i a)) t := by
    let p : Params I G →L[ℝ] ℝ := (coord i a).comp (ContinuousLinearMap.fst ℝ _ _)
    simpa [p, coord, Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using
      (p.hasFDerivAt.comp_hasDerivAt t h).fun_pow 2
  have h2 (i : I) (a : G) : HasDerivAt (fun s => ((x s).2.1 i a)^2)
      (2 * (v.2.1 i a * (x t).2.1 i a)) t := by
    let p : Params I G →L[ℝ] ℝ := (coord i a).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
    simpa [p, coord, Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using
      (p.hasFDerivAt.comp_hasDerivAt t h).fun_pow 2
  have h3 (i : I) (a : G) : HasDerivAt (fun s => ((x s).2.2 i a)^2)
      (2 * (v.2.2 i a * (x t).2.2 i a)) t := by
    let p : Params I G →L[ℝ] ℝ := (coord i a).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
    simpa [p, coord, Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using
      (p.hasFDerivAt.comp_hasDerivAt t h).fun_pow 2
  have hi (i : I) := ((HasDerivAt.fun_sum (u := Finset.univ) (fun a _ => h1 i a)).add
      (HasDerivAt.fun_sum (u := Finset.univ) (fun a _ => h2 i a))).add
      (HasDerivAt.fun_sum (u := Finset.univ) (fun a _ => h3 i a))
  have hAll := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hi i)
  simpa only [normSq, networkSqNorm, parameterSqNorm, sqNorm, dot_coordinates,
    Finset.mul_sum, mul_add, Pi.add_apply] using hAll

theorem hasDerivAt_normSq_of_clarke (rate : ℝ) {x : ℝ → Params I G}
    {v : Params I G} {t : ℝ} (h : HasDerivAt x v t)
    (hv : -euclideanCovector v ∈ clarke rate (x t)) :
    HasDerivAt (fun s => normSq (x s)) (-4 * logitSlope rate (x t) 1) t := by
  have hPair := clarke_apply_radial rate (x t) hv
  have he : 2 * euclideanCovector v (x t) = -4 * logitSlope rate (x t) 1 := by
    simp only [ContinuousLinearMap.neg_apply] at hPair
    linarith
  simpa only [he] using hasDerivAt_normSq h

/-- Radial identity for almost every time of the original inclusion, including ties. -/
theorem ae_hasDerivAt_normSq_on_tail (rate T : ℝ) (x v : ℝ → Params I G)
    (hx : ∀ᵐ t : ℝ, T < t → HasDerivAt x (v t) t)
    (hv : ∀ᵐ t : ℝ, T < t → -euclideanCovector (v t) ∈ clarke rate (x t)) :
    ∀ᵐ t : ℝ, T < t →
      HasDerivAt (fun s => normSq (x s)) (-4 * logitSlope rate (x t) 1) t := by
  filter_upwards [hx,hv] with t ht htc hT
  exact hasDerivAt_normSq_of_clarke rate (ht hT) (htc hT)

theorem logitScale_smul (rate : ℝ) (p : Params I G) {r : ℝ} (hr : 0 ≤ r) (s : ℝ) :
    logitScaleObjective rate (r • p).1 (r • p).2.1 (r • p).2.2 s =
      logitScaleObjective rate p.1 p.2.1 p.2.2 (r^2 * s) := by
  have hF : rawLogits (r • p) = fun a b c => r^2 * rawLogits p a b c := by
    funext a b c
    exact networkLogits_scale p.1 p.2.1 p.2.2 hr a b c
  have hn : normSq (r • p) = r^2 * normSq p := by
    exact networkSqNorm_scale p.1 p.2.1 p.2.2 r
  change tableMean (fun a b => crossEntropy (fun c => s * rawLogits (r • p) a b c) (a*b)) +
    s * (rate * normSq (r • p)) = _
  rw [hF, hn]
  change _ = tableMean (fun a b => crossEntropy (fun c => (r^2 * s) * rawLogits p a b c) (a*b)) +
    (r^2 * s) * (rate * normSq p)
  have hscale (a b c : G) : s * (r^2 * rawLogits p a b c) = (r^2 * s) * rawLogits p a b c := by
    ring
  simp only [hscale]
  ring

theorem logitSlope_smul_at_one (rate : ℝ) (p : Params I G) {r : ℝ} (hr : 0 ≤ r) :
    logitSlope rate (r • p) 1 = r^2 * logitSlope rate p (r^2) := by
  have hScale : HasDerivAt (fun s : ℝ => r^2 * s) (r^2) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).const_mul (r^2)
  have he : HasDerivAt (fun s : ℝ => logitScaleObjective rate p.1 p.2.1 p.2.2 (r^2*s))
      (r^2 * logitSlope rate p (r^2)) 1 := by
    simpa [Function.comp_def, mul_comm] using
      (hasDerivAt_logitScale rate p (r^2*(1:ℝ))).comp (1:ℝ) hScale
  have hh := (hasDerivAt_logitScale rate (r • p) 1).congr_of_eventuallyEq
    (Eventually.of_forall fun s => (logitScale_smul rate p hr s).symm)
  exact hh.unique he

theorem logitSlope_eq_quotient_add (rate : ℝ) (p : Params I G) {s : ℝ} (hs : 0 < s) :
    logitSlope rate p s = lossQuotient rate p s + s * deriv (lossQuotient rate p) s := by
  let F := logitScaleObjective rate p.1 p.2.1 p.2.2
  have hq := ((hasDerivAt_logitScale rate p s).sub_const (F 0)).div (hasDerivAt_id s) hs.ne'
  change logitSlope rate p s = (F s - F 0) / s + s *
    deriv ((fun u => F u - F 0) / id) s
  rw [hq.deriv]
  simp only [id_eq, mul_one]
  field_simp [hs.ne']; ring

/-- The physical radial equation in squared scale and the normalized-direction quotient. -/
theorem hasDerivAt_normSq_normalized (rate : ℝ) {x : ℝ → Params I G}
    {v p : Params I G} {t r : ℝ} (h : HasDerivAt x v t)
    (hv : -euclideanCovector v ∈ clarke rate (x t)) (hr : 0 < r)
    (hxp : x t = r • p) :
    HasDerivAt (fun u => normSq (x u))
      (-4 * r^2 * (lossQuotient rate p (r^2) + r^2 * deriv (lossQuotient rate p) (r^2))) t := by
  have he : -4 * logitSlope rate (x t) 1 =
      -4 * r^2 * (lossQuotient rate p (r^2) + r^2 * deriv (lossQuotient rate p) (r^2)) := by
    rw [hxp, logitSlope_smul_at_one rate p hr.le,
      logitSlope_eq_quotient_add rate p (sq_pos_of_pos hr)]
    ring
  simpa only [he] using hasDerivAt_normSq_of_clarke rate h hv

#print axioms hasDerivAt_normSq
#print axioms hasDerivAt_normSq_of_clarke
#print axioms ae_hasDerivAt_normSq_on_tail
#print axioms hasDerivAt_normSq_normalized

end
end MAIS.SelectionRadialFlow
