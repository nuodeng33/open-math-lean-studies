module

public import MAISDecayObjective
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Convex.Hull

@[expose] public section

/-!
# Exact common radial derivative for the finite ReLU objective

A closed gate mask is any choice of one of the polynomial formulas at a
zero activation. This file relates the true finite loss to every frozen
mask along a positive ray, and checks the derivative and its convex hull.
-/

open scoped BigOperators Topology
open Filter Set MAIS.Decay

namespace MAIS.SelectionRadial

noncomputable section

variable {G I : Type*} [Group G] [Fintype G] [Fintype I]

abbrev Params (I G : Type*) := (I → G → ℝ) × (I → G → ℝ) × (I → G → ℝ)

abbrev GateMask (I G : Type*) := I → G → G → Bool

def normSq (p : Params I G) : ℝ := networkSqNorm p.1 p.2.1 p.2.2

def rawLogits (p : Params I G) : G → G → G → ℝ := networkLogits p.1 p.2.1 p.2.2

def ClosedAt (b : GateMask I G) (p : Params I G) : Prop :=
  ∀ i a c, if b i a c then 0 ≤ p.1 i a + p.2.1 i c else p.1 i a + p.2.1 i c ≤ 0

def frozenLogits (b : GateMask I G) (p : Params I G) (a c d : G) : ℝ :=
  ∑ i, (if b i a c then p.1 i a + p.2.1 i c else 0) * p.2.2 i d

def frozenObjective (rate : ℝ) (b : GateMask I G) (p : Params I G) : ℝ :=
  tableMean (fun a c => crossEntropy (frozenLogits b p a c) (a * c)) + rate * normSq p

omit [Group G] [Fintype G] in
theorem frozen_eq_raw (b : GateMask I G) (p : Params I G) (hb : ClosedAt b p) :
    frozenLogits b p = rawLogits p := by
  funext a c d
  unfold frozenLogits rawLogits networkLogits
  apply Finset.sum_congr rfl
  intro i _
  specialize hb i a c
  cases h : b i a c <;> simp [h] at hb ⊢
  · exact Or.inr hb
  · rw [max_eq_right hb, mul_comm]

omit [Group G] [Fintype G] in
theorem frozenLogits_smul (b : GateMask I G) (p : Params I G) (r : ℝ) (a c d : G) :
    frozenLogits b (r • p) a c d = r ^ 2 * frozenLogits b p a c d := by
  unfold frozenLogits
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases b i a c
  · simp
  · simp [smul_eq_mul]
    ring

def tiltedMean (z : G → ℝ) (t : ℝ) : ℝ :=
  (∑ c, z c * Real.exp (t * z c)) / (∑ c, Real.exp (t * z c))

theorem hasDerivAt_scaled_crossEntropy (z : G → ℝ) (label : G) (t : ℝ) :
    HasDerivAt (fun s : ℝ => crossEntropy (fun c => s * z c) label)
      (tiltedMean z t - z label) t := by
  have hd (c : G) : HasDerivAt (fun s : ℝ => Real.exp (s * z c))
      (z c * Real.exp (t * z c)) t := by
    have hlin : HasDerivAt (fun y : ℝ => y * z c) (z c) t := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id t).mul_const (z c)
    simpa only [mul_comm] using hlin.exp
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun c _ => hd c)
  have hpos : 0 < ∑ c, Real.exp (t * z c) :=
    Finset.sum_pos (fun c _ => Real.exp_pos _) Finset.univ_nonempty
  have hh := (hsum.log hpos.ne').sub ((hasDerivAt_id t).mul_const (z label))
  convert hh using 1
  · funext x
    rfl
  · simp [tiltedMean]

def logitSlope (rate : ℝ) (p : Params I G) (t : ℝ) : ℝ :=
  tableMean (fun a c => tiltedMean (rawLogits p a c) t - rawLogits p a c (a * c)) + rate * normSq p

theorem hasDerivAt_logitScale (rate : ℝ) (p : Params I G) (t : ℝ) :
    HasDerivAt (logitScaleObjective rate p.1 p.2.1 p.2.2) (logitSlope rate p t) t := by
  have hRows (a : G) := HasDerivAt.fun_sum (u := Finset.univ) (fun c _ =>
    hasDerivAt_scaled_crossEntropy (rawLogits p a c) (a * c) t)
  have hTable := HasDerivAt.fun_sum (u := Finset.univ) (fun a _ => hRows a)
  have hh := (hTable.div_const ((Fintype.card G : ℝ)^2)).add
    ((hasDerivAt_id t).mul_const (rate * normSq p))
  convert hh using 1
  · funext x
    rfl
  · simp [logitSlope, tableMean]

theorem frozenObjective_ray (rate : ℝ) (b : GateMask I G) (p : Params I G)
    (hb : ClosedAt b p) (r : ℝ) :
    frozenObjective rate b (r • p) = logitScaleObjective rate p.1 p.2.1 p.2.2 (r^2) := by
  unfold frozenObjective logitScaleObjective
  have hLog : frozenLogits b (r • p) = fun a c d => r^2 * rawLogits p a c d := by
    funext a c d
    rw [frozenLogits_smul, frozen_eq_raw b p hb]
  have hNorm : normSq (r • p) = r^2 * normSq p := by
    exact networkSqNorm_scale p.1 p.2.1 p.2.2 r
  rw [hLog, hNorm]
  simp only [rawLogits, normSq]
  ring

private theorem deriv_comp_sq_one {f : ℝ → ℝ} {d : ℝ}
    (h : HasDerivAt f d 1) : HasDerivAt (fun r : ℝ => f (r ^ 2)) (2 * d) 1 := by
  have hsq : HasDerivAt (fun r : ℝ => r ^ 2) 2 1 := by
    simpa using hasDerivAt_pow 2 (1 : ℝ)
  have hh := h.scomp_of_eq (1 : ℝ) hsq (by norm_num : (1 : ℝ) = 1 ^ 2)
  exact hh.congr_deriv (smul_eq_mul (2 : ℝ) d)

theorem frozenFace_radial (rate : ℝ) (b : GateMask I G) (p : Params I G)
    (hb : ClosedAt b p) :
    HasDerivAt (fun r : ℝ => frozenObjective rate b (r • p)) (2 * logitSlope rate p 1) 1 := by
  have h' := deriv_comp_sq_one (hasDerivAt_logitScale rate p 1)
  have heq : (fun r : ℝ => frozenObjective rate b (r • p)) =
      (fun r : ℝ => logitScaleObjective rate p.1 p.2.1 p.2.2 (r^2)) :=
    funext (frozenObjective_ray rate b p hb)
  rw [heq]
  exact h'

/-- All closed masks have the same evaluation on the radial direction. -/
theorem frozenFace_fderiv_apply_radial (rate : ℝ) (b : GateMask I G) (p : Params I G)
    (hb : ClosedAt b p) {L : Params I G →L[ℝ] ℝ}
    (hL : HasFDerivAt (frozenObjective rate b) L p) : L p = 2 * logitSlope rate p 1 := by
  have hp : HasDerivAt (fun r : ℝ => r • p) p 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const p
  have hL' : HasFDerivAt (frozenObjective rate b) L ((1 : ℝ) • p) := by simpa using hL
  have hc := hL'.comp_hasDerivAt (1 : ℝ) hp
  exact hc.unique (frozenFace_radial rate b p hb)

/-- The radial evaluation also holds for every convex combination of such derivatives. -/
theorem convexHull_closedFace_radial (rate : ℝ) (p : Params I G)
    {L : Params I G →L[ℝ] ℝ}
    (hL : L ∈ convexHull ℝ {M : Params I G →L[ℝ] ℝ |
      ∃ b : GateMask I G, ClosedAt b p ∧ HasFDerivAt (frozenObjective rate b) M p}) :
    L p = 2 * logitSlope rate p 1 := by
  let S : Set (Params I G →L[ℝ] ℝ) := {M | M p = 2 * logitSlope rate p 1}
  have hsub : {M : Params I G →L[ℝ] ℝ |
      ∃ b : GateMask I G, ClosedAt b p ∧ HasFDerivAt (frozenObjective rate b) M p} ⊆ S := by
    rintro M ⟨b, hb, hM⟩
    exact frozenFace_fderiv_apply_radial rate b p hb hM
  have hconv : Convex ℝ S := by
    intro M hM N hN a c _ha _hc hs
    change M p = _ at hM
    change N p = _ at hN
    change (a • M + c • N) p = _
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, hM, hN]
    rw [← add_mul, hs, one_mul]
  exact convexHull_min hsub hconv hL

def objective (rate : ℝ) (p : Params I G) : ℝ :=
  decayObjective rate p.1 p.2.1 p.2.2

set_option maxHeartbeats 2500000 in
theorem hasDerivAt_objective_ray (rate : ℝ) (p : Params I G) :
    HasDerivAt (fun r : ℝ => objective rate (r • p)) (2 * logitSlope rate p 1) 1 := by
  have hsq : HasDerivAt (fun r : ℝ => r ^ 2) 2 1 := by
    simpa using hasDerivAt_pow 2 (1 : ℝ)
  have h : HasDerivAt (fun r : ℝ => logitScaleObjective rate p.1 p.2.1 p.2.2 (r^2))
      (2 * logitSlope rate p 1) 1 := by
    simpa only [Function.comp_def, one_pow, smul_eq_mul] using
      (hasDerivAt_logitScale rate p ((1 : ℝ)^2)).scomp (1 : ℝ) hsq
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with r hr
  exact (logitScaleObjective_eq_decayObjective rate p.1 p.2.1 p.2.2 hr.le).symm

theorem objective_fderiv_apply_radial (rate : ℝ) (p : Params I G)
    {L : Params I G →L[ℝ] ℝ} (hL : HasFDerivAt (objective rate) L p) :
    L p = 2 * logitSlope rate p 1 := by
  have hp : HasDerivAt (fun r : ℝ => r • p) p 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const p
  have hL' : HasFDerivAt (objective rate) L ((1 : ℝ) • p) := by simpa using hL
  have hc := hL'.comp_hasDerivAt (1 : ℝ) hp
  exact hc.unique (hasDerivAt_objective_ray rate p)

theorem continuous_logitSlope (rate t : ℝ) :
    Continuous (fun p : Params I G => logitSlope rate p t) := by
  have hZ (a c d : G) : Continuous (fun p : Params I G => rawLogits p a c d) := by
    unfold rawLogits networkLogits
    fun_prop
  have hMean (a c : G) : Continuous (fun p : Params I G => tiltedMean (rawLogits p a c) t) := by
    unfold tiltedMean
    apply Continuous.div
    · exact continuous_finsetSum Finset.univ
        (fun d _ => (hZ a c d).mul (Real.continuous_exp.comp (continuous_const.mul (hZ a c d))))
    · exact continuous_finsetSum Finset.univ
        (fun d _ => Real.continuous_exp.comp (continuous_const.mul (hZ a c d)))
    · intro p
      exact (Finset.sum_pos (fun d _ => Real.exp_pos (t * rawLogits p a c d))
        Finset.univ_nonempty).ne'
  unfold logitSlope tableMean normSq networkSqNorm parameterSqNorm sqNorm
  fun_prop

/-- Sequential limits of derivatives of the actual, unfrozen objective. -/
def reachable (rate : ℝ) (p : Params I G) : Set (Params I G →L[ℝ] ℝ) :=
  { L | ∃ (x : ℕ → Params I G) (D : ℕ → Params I G →L[ℝ] ℝ),
      Tendsto x atTop (𝓝 p) ∧ Tendsto D atTop (𝓝 L) ∧
        ∀ n, HasFDerivAt (objective rate) (D n) (x n) }

/-- The finite-dimensional Clarke subdifferential expressed in covectors. -/
def clarke (rate : ℝ) (p : Params I G) : Set (Params I G →L[ℝ] ℝ) :=
  closure (convexHull ℝ (reachable rate p))

theorem reachable_apply_radial (rate : ℝ) (p : Params I G)
    {L : Params I G →L[ℝ] ℝ} (hL : L ∈ reachable rate p) :
    L p = 2 * logitSlope rate p 1 := by
  obtain ⟨x, D, hx, hD, hdiff⟩ := hL
  have he : Continuous (fun v : (Params I G →L[ℝ] ℝ) × Params I G => v.1 v.2) :=
    continuous_fst.clm_apply continuous_snd
  have hLeft : Tendsto (fun n => D n (x n)) atTop (𝓝 (L p)) :=
    (he.tendsto (L,p)).comp (hD.prodMk_nhds hx)
  have hRight : Tendsto (fun n => 2 * logitSlope rate (x n) 1) atTop
      (𝓝 (2 * logitSlope rate p 1)) :=
    ((continuous_logitSlope (I := I) (G := G) rate 1).tendsto p |>.comp hx).const_mul 2
  have heq : (fun n => 2 * logitSlope rate (x n) 1) =ᶠ[atTop] fun n => D n (x n) :=
    Eventually.of_forall (fun n => (objective_fderiv_apply_radial rate (x n) (hdiff n)).symm)
  exact tendsto_nhds_unique (hLeft.congr' heq.symm) hRight

/-- Every Clarke subgradient of the original objective has the exact same radial pairing. -/
theorem clarke_apply_radial (rate : ℝ) (p : Params I G)
    {L : Params I G →L[ℝ] ℝ} (hL : L ∈ clarke rate p) :
    L p = 2 * logitSlope rate p 1 := by
  let S : Set (Params I G →L[ℝ] ℝ) := {M | M p = 2 * logitSlope rate p 1}
  have hsub : reachable rate p ⊆ S := fun M hM => reachable_apply_radial rate p hM
  have hconv : Convex ℝ S := by
    intro M hM N hN a c _ha _hc hs
    change M p = _ at hM
    change N p = _ at hN
    change (a • M + c • N) p = _
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, hM, hN]
    rw [← add_mul, hs, one_mul]
  have hclosed : IsClosed S :=
    isClosed_eq (continuous_id.clm_apply continuous_const) continuous_const
  exact closure_minimal (convexHull_min hsub hconv) hclosed hL

omit [Group G] [Fintype I] in
theorem tiltedMean_const [Nonempty G] (z t : ℝ) : tiltedMean (fun _ : G => z) t = z := by
  have hpos : 0 < ∑ _ : G, Real.exp (t * z) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  unfold tiltedMean
  rw [← Finset.mul_sum]
  exact mul_div_cancel_right₀ _ hpos.ne'

/-- A nonzero Clarke-critical parameter has at least one nonzero centered logit. -/
theorem centeredLogits_nonzero_of_critical {rate : ℝ} (hrate : 0 < rate) (p : Params I G)
    (hp : p ≠ 0) (hcrit : 0 ∈ clarke rate p) :
    ∃ a c d, center (rawLogits p a c) d ≠ 0 := by
  by_contra! hf
  have hConst (a c : G) : rawLogits p a c = fun _ => mean (rawLogits p a c) := by
    funext d
    exact sub_eq_zero.mp (hf a c d)
  have ht (a c : G) : tiltedMean (rawLogits p a c) 1 - rawLogits p a c (a*c) = 0 := by
    nth_rw 1 [hConst a c]
    rw [tiltedMean_const]
    exact sub_eq_zero.mpr ((sub_eq_zero.mp (hf a c (a*c))).symm)
  have hn : 0 < normSq p := by
    apply networkSqNorm_pos_of_weights_ne_zero
    by_contra! h
    exact hp (Prod.ext h.1 (Prod.ext h.2.1 h.2.2))
  have hSlope : logitSlope rate p 1 = rate * normSq p := by
    simp [logitSlope, tableMean, ht]
  have h := clarke_apply_radial rate p hcrit
  rw [hSlope] at h
  have hpos := mul_pos hrate hn
  simp at h
  rcases h with h | h <;> linarith

#print axioms frozen_eq_raw
#print axioms hasDerivAt_scaled_crossEntropy
#print axioms frozenFace_radial
#print axioms convexHull_closedFace_radial
#print axioms hasDerivAt_objective_ray
#print axioms clarke_apply_radial
#print axioms centeredLogits_nonzero_of_critical

end
end MAIS.SelectionRadial
