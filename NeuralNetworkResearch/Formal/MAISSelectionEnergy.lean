import MAISSelectionFace
import MAISSelectionRelativeFlow
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Energy dissipation for the finite MAIS Clarke flow

The velocity annihilates every tied gate almost everywhere. Along the
trajectory, all compatible masks and all Clarke covectors then give the same
energy derivative. The Euclidean Clarke inclusion identifies that derivative
with the negative squared speed in the actual parameter coordinates.
-/

open Filter MeasureTheory Set
open scoped BigOperators Interval NNReal Topology
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionFace MAIS.SelectionRelativeFlow

namespace MAIS.SelectionEnergy

noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [Group G]

private def coordinate (i : I) (a : G) : (I → G → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : G => ℝ) a).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => G → ℝ) i)

private def firstWeight (i : I) (a : G) : Params I G →L[ℝ] ℝ :=
  (coordinate i a).comp (ContinuousLinearMap.fst ℝ _ _)

private def secondWeight (i : I) (a : G) : Params I G →L[ℝ] ℝ :=
  (coordinate i a).comp ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

private def outputWeight (i : I) (a : G) : Params I G →L[ℝ] ℝ :=
  (coordinate i a).comp ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

/-- Identification of a parameter vector with its covector for the Euclidean
inner product over all input and output weights. -/
def euclideanCovector (v : Params I G) : Params I G →L[ℝ] ℝ :=
  ∑ i, ((∑ a, v.1 i a • firstWeight i a) + (∑ a, v.2.1 i a • secondWeight i a) +
    ∑ a, v.2.2 i a • outputWeight i a)

omit [Group G] in
theorem euclideanCovector_apply_coordinates (v p : Params I G) : euclideanCovector v p =
    ∑ i, ((∑ a, v.1 i a * p.1 i a) + (∑ a, v.2.1 i a * p.2.1 i a) +
          ∑ a, v.2.2 i a * p.2.2 i a) := by
  unfold euclideanCovector
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  rfl

omit [Group G] in
theorem hasDerivAt_euclidean_normSq {x : ℝ → Params I G} {v : Params I G} {t : ℝ}
    (h : HasDerivAt x v t) :
    HasDerivAt (fun s => normSq (x s)) (2 * euclideanCovector v (x t)) t := by
  have h1 (i : I) (a : G) : HasDerivAt (fun s => ((x s).1 i a)^2)
      (2 * (v.1 i a * (x t).1 i a)) t := by
    let p : Params I G →L[ℝ] ℝ := firstWeight i a
    simpa [p, firstWeight, coordinate, Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using
      (p.hasFDerivAt.comp_hasDerivAt t h).pow 2
  have h2 (i : I) (a : G) : HasDerivAt (fun s => ((x s).2.1 i a)^2)
      (2 * (v.2.1 i a * (x t).2.1 i a)) t := by
    let p : Params I G →L[ℝ] ℝ := secondWeight i a
    simpa [p, secondWeight, coordinate, Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using
      (p.hasFDerivAt.comp_hasDerivAt t h).pow 2
  have h3 (i : I) (a : G) : HasDerivAt (fun s => ((x s).2.2 i a)^2)
      (2 * (v.2.2 i a * (x t).2.2 i a)) t := by
    let p : Params I G →L[ℝ] ℝ := outputWeight i a
    simpa [p, outputWeight, coordinate, Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using
      (p.hasFDerivAt.comp_hasDerivAt t h).pow 2
  have hi (i : I) := ((HasDerivAt.fun_sum (u := Finset.univ) (fun a _ => h1 i a)).add
      (HasDerivAt.fun_sum (u := Finset.univ) (fun a _ => h2 i a))).add
      (HasDerivAt.fun_sum (u := Finset.univ) (fun a _ => h3 i a))
  have hAll := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hi i)
  simpa only [normSq, networkSqNorm, parameterSqNorm, sqNorm, euclideanCovector_apply_coordinates,
    Finset.mul_sum, mul_add, Pi.add_apply] using hAll

omit [Group G] in
@[simp] theorem euclideanCovector_apply_self (v : Params I G) :
    euclideanCovector v v = normSq v := by
  simp [euclideanCovector, normSq, networkSqNorm, parameterSqNorm, sqNorm, firstWeight,
    secondWeight, outputWeight, coordinate, smul_eq_mul, pow_two]

omit [Group G] in
theorem normSq_nonneg (v : Params I G) : 0 ≤ normSq v := by
  unfold normSq networkSqNorm parameterSqNorm sqNorm
  positivity

omit [Group G] in
/-- The squared maximum coordinate is bounded by the squared Euclidean norm. -/
theorem norm_sq_le_normSq (v : Params I G) : ‖v‖ ^ 2 ≤ normSq v := by
  apply (Real.le_sqrt (norm_nonneg _) (normSq_nonneg v)).mp
  have hs := Real.sqrt_nonneg (normSq v)
  have h (w : G → ℝ) (a : G) : (w a) ^ 2 ≤ sqNorm w :=
    Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (Finset.mem_univ a)
  have hb (i : I) : parameterSqNorm (v.1 i) (v.2.1 i) (v.2.2 i) ≤ normSq v := by
    unfold normSq networkSqNorm
    exact Finset.single_le_sum (f := fun j => parameterSqNorm (v.1 j) (v.2.1 j) (v.2.2 j))
      (fun j _ => by unfold parameterSqNorm sqNorm; positivity)
      (Finset.mem_univ i)
  have hs₁ (i : I) : sqNorm (v.1 i) ≤ normSq v := by
    have hpos : 0 ≤ sqNorm (v.2.1 i) + sqNorm (v.2.2 i) := by unfold sqNorm; positivity
    unfold parameterSqNorm at hb
    linarith [hb i]
  have hs₂ (i : I) : sqNorm (v.2.1 i) ≤ normSq v := by
    have hpos : 0 ≤ sqNorm (v.1 i) + sqNorm (v.2.2 i) := by unfold sqNorm; positivity
    unfold parameterSqNorm at hb
    linarith [hb i]
  have hs₃ (i : I) : sqNorm (v.2.2 i) ≤ normSq v := by
    have hpos : 0 ≤ sqNorm (v.1 i) + sqNorm (v.2.1 i) := by unfold sqNorm; positivity
    unfold parameterSqNorm at hb
    linarith [hb i]
  simp only [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg hs, Real.norm_eq_abs]
  refine ⟨fun i a => ?_, fun i a => ?_, fun i a => ?_⟩
  · exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact (h (v.1 i) a).trans (hs₁ i))
  · exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact (h (v.2.1 i) a).trans (hs₂ i))
  · exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact (h (v.2.2 i) a).trans (hs₃ i))

omit [Group G] in
private theorem hasDerivAt_gate {x : ℝ → Params I G} {v : Params I G} {t : ℝ}
    (h : HasDerivAt x v t) (i : I) (a c : G) :
    HasDerivAt (fun z => gate (x z) i a c) (gate v i a c) t := by
  let L := firstWeight i a + secondWeight i c
  simpa [L, Function.comp_def, firstWeight, secondWeight, coordinate, gate] using
    L.hasFDerivAt.comp_hasDerivAt t h

omit [Group G] in
/-- Even when a zero gate recurs on an arbitrary set of times, the velocity
annihilates that gate almost everywhere on its zero set. -/
theorem ae_tangent_of_hasDerivAt (x v : ℝ → Params I G) :
    ∀ᵐ t : ℝ, HasDerivAt x (v t) t → Tangent (x t) (v t) := by
  have hz (i : I) (a c : G) :
      ∀ᵐ t : ℝ, HasDerivAt x (v t) t → gate (x t) i a c = 0 → gate (v t) i a c = 0 := by
    let s := {t : ℝ | gate (x t) i a c = 0}
    have h := ae_deriv_eq_of_eqOn s
      (p := fun t => gate (x t) i a c) (q := fun _ => (0 : ℝ)) (fun _ hs => hs)
    filter_upwards [h] with t ht hvel hgate
    have hd := hasDerivAt_gate hvel i a c
    simpa only [hd.deriv, deriv_const] using
      ht hgate hd.differentiableAt (differentiableAt_const 0)
  have h := ae_all_iff.2 (fun i => ae_all_iff.2 (fun a => ae_all_iff.2 (hz i a)))
  filter_upwards [h] with t ht hvel i a c hgate
  exact ht i a c hvel hgate

theorem continuous_objective (rate : ℝ) : Continuous (objective rate : Params I G → ℝ) := by
  have hlogit (a c d : G) : Continuous (fun p : Params I G => rawLogits p a c d) := by
    unfold rawLogits networkLogits
    fun_prop
  have hCE (a c : G) : Continuous (fun p : Params I G =>
      crossEntropy (rawLogits p a c) (a * c)) := by
    unfold crossEntropy
    apply Continuous.sub _ (hlogit a c (a * c))
    apply Continuous.log
    · fun_prop
    · intro p
      exact (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne'
  change Continuous (fun p : Params I G =>
    tableMean (fun a c => crossEntropy (rawLogits p a c) (a * c)) + rate * normSq p)
  unfold tableMean normSq networkSqNorm parameterSqNorm sqNorm
  fun_prop

private theorem objective_eq_frozen (rate : ℝ) (p : Params I G) :
    objective rate p = frozenObjective rate (maskAt p) p := by
  unfold objective decayObjective networkCrossEntropy frozenObjective normSq
  rw [frozen_eq_raw _ _ (closedAt_maskAt p)]
  rfl

private theorem bounded_frozenObjective_fderiv (rate r : ℝ) :
    ∃ C : ℝ≥0, ∀ (b : GateMask I G) (p : Params I G), p ∈ Metric.closedBall 0 r →
      ‖fderiv ℝ (frozenObjective rate b) p‖₊ ≤ C := by
  classical
  let S := Metric.closedBall (0 : Params I G) r
  have hs : IsCompact S := isCompact_closedBall _ _
  have hbranch (b : GateMask I G) :
      ∃ C : ℝ≥0, ∀ p ∈ S, ‖fderiv ℝ (frozenObjective rate b) p‖₊ ≤ C := by
    have hnorm : Continuous (fun p : Params I G => ‖fderiv ℝ (frozenObjective rate b) p‖₊) :=
      ((smooth_frozenObjective rate b).continuous_fderiv (by simp)).nnnorm
    obtain ⟨C, hC⟩ := hs.bddAbove_image hnorm.continuousOn
    exact ⟨C, fun p hp => hC ⟨p, hp, rfl⟩⟩
  choose C hC using hbranch
  exact ⟨Finset.univ.sup C, fun b p hp =>
    (hC b p hp).trans (Finset.le_sup (f := C) (Finset.mem_univ b))⟩

/-- On each parameter ball the actual energy has a common Lipschitz bound,
including pairs of parameters whose segment meets several gate faces. -/
theorem lipschitzOnWith_objective_closedBall (rate r : ℝ) :
    ∃ C : ℝ≥0, LipschitzOnWith C (objective rate)
      (Metric.closedBall (0 : Params I G) r) := by
  classical
  let S := Metric.closedBall (0 : Params I G) r
  have hconv : Convex ℝ S := convex_closedBall _ _
  obtain ⟨K, hK⟩ := bounded_frozenObjective_fderiv (I := I) (G := G) rate r
  have hbranch (b : GateMask I G) : LipschitzOnWith K (frozenObjective rate b) S := by
    have hsm := smooth_frozenObjective rate b
    exact Convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun p _ => hsm.differentiable (by simp) p) (hK b) hconv
  refine ⟨K, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro p hp q hq
  let s (t : ℝ) := min (max 0 t) 1
  let y (t : ℝ) := p + s t • (q - p)
  have hsLip : LipschitzWith 1 s :=
    (LipschitzWith.id.const_max 0).min_const 1
  have hY : LipschitzWith ‖q - p‖₊ y := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    change dist (p + s a • (q - p)) (p + s b • (q - p)) ≤ ‖q - p‖ * dist a b
    rw [dist_eq_norm, show (p + s a • (q - p)) - (p + s b • (q - p)) =
      (s a - s b) • (q - p) by module, norm_smul, ← dist_eq_norm, mul_comm]
    simpa using mul_le_mul_of_nonneg_left (hsLip.dist_le_mul a b) (norm_nonneg (q - p))
  have hYS (t : ℝ) : y t ∈ S := by
    have h₀ : 0 ≤ s t := le_min (le_max_left 0 t) zero_le_one
    have h₁ : s t ≤ 1 := min_le_right _ _
    have heq : y t = (1 - s t) • p + s t • q := by dsimp [y]; module
    rw [heq]
    exact hconv hp hq (sub_nonneg.mpr h₁) h₀ (by ring)
  have hY0 : y 0 = p := by simp [y, s]
  have hY1 : y 1 = q := by simp [y, s]
  have hLip := lipschitz_finite_selection (K := K * ‖q - p‖₊) (fun t => maskAt (y t))
    (fun b t => frozenObjective rate b (y t)) (fun t => objective rate (y t))
    ((continuous_objective rate).comp hY.continuous)
    (fun t => objective_eq_frozen rate (y t))
    (fun b => LipschitzWith.of_dist_le_mul fun a c => by
      have h := (hbranch b).dist_le_mul (y a) (hYS a) (y c) (hYS c)
      have h' := mul_le_mul_of_nonneg_left (hY.dist_le_mul a c) K.coe_nonneg
      exact h.trans (by simpa only [NNReal.coe_mul, coe_nnnorm, mul_assoc] using h'))
  have h01 := hLip.dist_le_mul 0 1
  simpa [hY0, hY1, Real.dist_eq, dist_eq_norm, norm_sub_rev] using h01

/-- The derivative of the actual loss on a continuous, almost everywhere
differentiable path equals the pairing with every Clarke covector. -/
theorem ae_hasDerivAt_objective (rate : ℝ) (x v : ℝ → Params I G)
    (hx : Continuous x) (hvel : ∀ᵐ t : ℝ, HasDerivAt x (v t) t) :
    ∀ᵐ t : ℝ, ∀ L ∈ clarke rate (x t),
      HasDerivAt (fun z => objective rate (x z)) (L (v t)) t := by
  classical
  let f (b : GateMask I G) (z : ℝ) : ℝ := frozenObjective rate b (x z)
  let face := fun t => maskAt (x t)
  have hcont : Continuous (fun t => objective rate (x t)) :=
    (continuous_objective rate).comp hx
  have hsel (t : ℝ) : objective rate (x t) = f (face t) t :=
    objective_eq_frozen rate (x t)
  have hdiff (b : GateMask I G) : ∀ᵐ t : ℝ, DifferentiableAt ℝ (f b) t := by
    filter_upwards [hvel] with t ht
    exact ((smooth_frozenObjective rate b).differentiable (by simp) (x t)).comp t
      ht.differentiableAt
  have hbranch := ae_hasDerivAt_finite_selection face f _ hcont hsel hdiff
  filter_upwards [hbranch, hvel, ae_tangent_of_hasDerivAt x v] with t henergy ht htan
  intro L hL
  have hf := ((smooth_frozenObjective rate (face t)).differentiable (by simp) (x t)).hasFDerivAt
  have hd := hf.comp_hasDerivAt t ht
  rw [clarke_apply_tangent rate (face t) (x t) (v t) (closedAt_maskAt (x t)) (htan ht) hL,
    ← hd.deriv]
  exact henergy

/-- A trajectory of the Euclidean Clarke inclusion dissipates the true
objective at its squared Euclidean speed almost everywhere. -/
theorem ae_hasDerivAt_energy (rate : ℝ) (x v : ℝ → Params I G)
    (hx : Continuous x) (hvel : ∀ᵐ t : ℝ, HasDerivAt x (v t) t)
    (hflow : ∀ᵐ t : ℝ, -euclideanCovector (v t) ∈ clarke rate (x t)) :
    ∀ᵐ t : ℝ, HasDerivAt (fun z => objective rate (x z)) (-normSq (v t)) t := by
  filter_upwards [ae_hasDerivAt_objective rate x v hx hvel, hflow] with t ht hmem
  simpa using ht _ hmem

/-- The energy equation on a forward trajectory, with only continuity and
the velocity equation on its time domain. -/
theorem ae_hasDerivAt_energy_on_tail (rate T : ℝ) (x v : ℝ → Params I G)
    (hx : ContinuousOn x (Ici T))
    (hvel : ∀ᵐ t : ℝ, T < t → HasDerivAt x (v t) t)
    (hflow : ∀ᵐ t : ℝ, T < t → -euclideanCovector (v t) ∈ clarke rate (x t)) :
    ∀ᵐ t : ℝ, T < t →
      HasDerivAt (fun z => objective rate (x z)) (-normSq (v t)) t := by
  let y := fun t : ℝ => x (max T t)
  let w := fun t : ℝ => if T < t then v t else 0
  have hy : Continuous y := hx.comp_continuous (continuous_const.max continuous_id)
    (fun t => le_max_left T t)
  have hxeq {t : ℝ} (ht : T < t) : x =ᶠ[𝓝 t] y := by
    filter_upwards [Ioi_mem_nhds ht] with z hz
    simp [y, max_eq_right (mem_Ioi.mp hz).le]
  have hw (t : ℝ) (ht : t < T) : HasDerivAt y (w t) t := by
    have heq : y =ᶠ[𝓝 t] fun _ => x T := by
      filter_upwards [Iio_mem_nhds ht] with z hz
      simp [y, max_eq_left (mem_Iio.mp hz).le]
    simpa [w, not_lt_of_ge ht.le] using (hasDerivAt_const t (x T)).congr_of_eventuallyEq heq
  have hwhole : ∀ᵐ t : ℝ, HasDerivAt y (w t) t := by
    filter_upwards [hvel, (Set.countable_singleton T).ae_notMem volume] with t hvt hne
    rcases lt_or_gt_of_ne (show t ≠ T from hne) with ht | ht
    · exact hw t ht
    · simpa [w, ht] using (hvt ht).congr_of_eventuallyEq (hxeq ht).symm
  filter_upwards [ae_hasDerivAt_objective rate y w hy hwhole, hflow] with t ht hft hT
  have hc : -euclideanCovector (v t) ∈ clarke rate (y t) := by
    simpa [y, max_eq_right hT.le] using hft hT
  have hh := ht _ hc
  have heq : (fun z => objective rate (x z)) =ᶠ[𝓝 t] (fun z => objective rate (y z)) :=
    (hxeq hT).fun_comp (objective rate)
  simpa [w, hT] using hh.congr_of_eventuallyEq heq

private theorem integrate_lipschitzOn_deriv {e f : ℝ → ℝ} {a b : ℝ} {C : ℝ≥0}
    (hab : a ≤ b) (hLip : LipschitzOnWith C e (Icc a b))
    (hder : ∀ᵐ t : ℝ, t ∈ Ioo a b → HasDerivAt e (f t) t) :
    IntervalIntegrable f volume a b ∧ (∫ t in a..b, f t) = e b - e a := by
  let s (t : ℝ) := min (max a t) b
  have hs : LipschitzWith 1 s := (LipschitzWith.id.const_max a).min_const b
  have hsI (t : ℝ) : s t ∈ Icc a b :=
    ⟨le_min (le_max_left a t) hab, min_le_right _ _⟩
  let p (t : ℝ) := e (s t)
  have hp : LipschitzWith C p := LipschitzWith.of_dist_le_mul fun u v => by
    have h := hLip.dist_le_mul (s u) (hsI u) (s v) (hsI v)
    have h' := mul_le_mul_of_nonneg_left (hs.dist_le_mul u v) C.coe_nonneg
    exact h.trans (by simpa using h')
  have hinside {t : ℝ} (ht : t ∈ Ioo a b) : p =ᶠ[𝓝 t] e := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with z hz
    simp [p, s, max_eq_right hz.1.le, min_eq_left hz.2.le]
  have hleft {t : ℝ} (ht : t < a) : p =ᶠ[𝓝 t] fun _ => e a := by
    filter_upwards [Iio_mem_nhds ht] with z hz
    simp [p, s, max_eq_left (mem_Iio.mp hz).le, min_eq_left hab]
  have hright {t : ℝ} (ht : b < t) : p =ᶠ[𝓝 t] fun _ => e b := by
    filter_upwards [Ioi_mem_nhds ht] with z hz
    simp [p, s, min_eq_right ((mem_Ioi.mp hz).le.trans (le_max_right a z))]
  have hpdiff : ∀ᵐ t : ℝ, DifferentiableAt ℝ p t := by
    filter_upwards [hder, (Set.countable_singleton a).ae_notMem volume,
      (Set.countable_singleton b).ae_notMem volume] with t ht hna hnb
    rcases lt_or_gt_of_ne (show t ≠ a from hna) with ha | ha
    · exact ((hasDerivAt_const t (e a)).congr_of_eventuallyEq (hleft ha)).differentiableAt
    rcases lt_or_gt_of_ne (show t ≠ b from hnb) with hb | hb
    · exact ((ht ⟨ha, hb⟩).congr_of_eventuallyEq (hinside ⟨ha, hb⟩)).differentiableAt
    · exact ((hasDerivAt_const t (e b)).congr_of_eventuallyEq (hright hb)).differentiableAt
  obtain ⟨hint, hFTC⟩ := lipschitz_integral_deriv_eq_sub hp hpdiff hab
  have heq : deriv p =ᵐ[volume.restrict (uIoc a b)] f := by
    change ∀ᵐ t ∂volume.restrict (uIoc a b), deriv p t = f t
    rw [uIoc_of_le hab, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hder, (Set.countable_singleton b).ae_notMem volume] with t ht hnb hti
    have ht' : t ∈ Ioo a b := ⟨hti.1, lt_of_le_of_ne hti.2 (show t ≠ b from hnb)⟩
    exact ((ht ht').congr_of_eventuallyEq (hinside ht')).deriv
  refine ⟨hint.congr_ae heq, ?_⟩
  rw [← intervalIntegral.integral_congr_ae_restrict heq, hFTC]
  simp [p, s, min_eq_left hab, max_eq_right hab]

/-- Integrating the true energy equation on a compact time interval for a
trajectory that is Lipschitz there gives its total squared-speed dissipation. -/
theorem integral_energy_on_interval (rate T : ℝ) (x v : ℝ → Params I G)
    (hx : ContinuousOn x (Ici T))
    (hvel : ∀ᵐ t : ℝ, T < t → HasDerivAt x (v t) t)
    (hflow : ∀ᵐ t : ℝ, T < t → -euclideanCovector (v t) ∈ clarke rate (x t))
    {a b : ℝ} (ha : T ≤ a) (hab : a ≤ b) {K : ℝ≥0}
    (hLip : LipschitzOnWith K x (Icc a b)) :
    IntervalIntegrable (fun t => normSq (v t)) volume a b ∧
      (∫ t in a..b, normSq (v t)) = objective rate (x a) - objective rate (x b) := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hLip.continuousOn
  obtain ⟨C, hC⟩ := lipschitzOnWith_objective_closedBall (I := I) (G := G) rate R
  have hMap : MapsTo x (Icc a b) (Metric.closedBall 0 R) := fun t ht => by
    simpa [Metric.mem_closedBall] using hR t ht
  have hder : ∀ᵐ t : ℝ, t ∈ Ioo a b →
      HasDerivAt (fun z => objective rate (x z)) (-normSq (v t)) t := by
    filter_upwards [ae_hasDerivAt_energy_on_tail rate T x v hx hvel hflow] with t ht hmem
    exact ht (ha.trans_lt hmem.1)
  obtain ⟨hInt, hFTC⟩ := integrate_lipschitzOn_deriv hab (hC.comp hLip hMap) hder
  have hpos : IntervalIntegrable (fun t => normSq (v t)) volume a b := by
    convert hInt.neg using 1
    funext t
    change normSq (v t) = - -normSq (v t)
    simp
  refine ⟨hpos, ?_⟩
  rw [intervalIntegral.integral_neg] at hFTC
  change -(∫ t in a..b, normSq (v t)) = objective rate (x b) - objective rate (x a) at hFTC
  linarith

/-- The Clarke inclusion gives a Lipschitz bound on any compact trajectory
interval when the path increments are integrals of its velocity. -/
theorem trajectory_lipschitz_of_integral_velocity (rate T : ℝ) (x v : ℝ → Params I G)
    (hx : ContinuousOn x (Ici T))
    (hvel : ∀ᵐ t : ℝ, T < t → HasDerivAt x (v t) t)
    (hflow : ∀ᵐ t : ℝ, T < t → -euclideanCovector (v t) ∈ clarke rate (x t))
    {a b : ℝ} (ha : T ≤ a) (_hab : a ≤ b)
    (hFTC : ∀ u z, u ∈ Icc a b → z ∈ Icc a b → u ≤ z →
      (∫ t in u..z, v t) = x z - x u) :
    ∃ K : ℝ≥0, LipschitzOnWith K x (Icc a b) := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hx.mono (show Icc a b ⊆ Ici T from fun _ ht => ha.trans ht.1))
  obtain ⟨C, hC⟩ := bounded_frozenObjective_fderiv (I := I) (G := G) rate R
  have hBound : ∀ᵐ t : ℝ, t ∈ Ioc a b → ‖v t‖ ≤ (C : ℝ) := by
    filter_upwards [ae_tangent_of_hasDerivAt x v, hvel, hflow] with t htan hv hf ht
    have hTt := ha.trans_lt ht.1
    have hc := clarke_apply_tangent rate (maskAt (x t)) (x t) (v t) (closedAt_maskAt (x t))
      (htan (hv hTt)) (hf hTt)
    let L := fderiv ℝ (frozenObjective rate (maskAt (x t))) (x t)
    have hLv : L (v t) = -normSq (v t) := by simpa [L] using hc.symm
    have hnormL : ‖L‖ ≤ (C : ℝ) :=
      NNReal.coe_le_coe.mpr (hC (maskAt (x t)) (x t)
        (by simpa [Metric.mem_closedBall] using hR t ⟨ht.1.le, ht.2⟩))
    have hOp := (L.le_opNorm (v t)).trans
      (mul_le_mul_of_nonneg_right hnormL (norm_nonneg (v t)))
    rw [hLv, norm_neg, Real.norm_eq_abs, abs_of_nonneg (normSq_nonneg _)] at hOp
    by_cases hzero : ‖v t‖ = 0
    · simp [hzero]
    · have hpos := lt_of_le_of_ne (norm_nonneg (v t)) (Ne.symm hzero)
      have hsq := (norm_sq_le_normSq (v t)).trans hOp
      rw [pow_two] at hsq
      exact (mul_le_mul_iff_left₀ hpos).mp hsq
  have seg {u z : ℝ} (hu : u ∈ Icc a b) (hz : z ∈ Icc a b) (huz : u ≤ z) :
      dist (x z) (x u) ≤ (C : ℝ) * dist z u := by
    have hv : ∀ᵐ t : ℝ, t ∈ uIoc u z → ‖v t‖ ≤ (C : ℝ) := by
      filter_upwards [hBound] with t ht hmem
      rw [uIoc_of_le huz] at hmem
      exact ht ⟨hu.1.trans_lt hmem.1, hmem.2.trans hz.2⟩
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const_ae hv
    rwa [hFTC u z hu hz huz, ← dist_eq_norm, ← Real.dist_eq] at hi
  refine ⟨C, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro u hu z hz
  rcases le_total z u with huz | hzu
  · exact seg hz hu huz
  · rw [dist_comm (x u), dist_comm u]
    exact seg hu hz hzu

/-- The elementary integral formulation of the velocity gives the Lipschitz
bound needed in the energy identity. The bound itself follows from the
Clarke inclusion on the compact range of the trajectory. -/
theorem integral_energy_of_integral_velocity (rate T : ℝ) (x v : ℝ → Params I G)
    (hx : ContinuousOn x (Ici T))
    (hvel : ∀ᵐ t : ℝ, T < t → HasDerivAt x (v t) t)
    (hflow : ∀ᵐ t : ℝ, T < t → -euclideanCovector (v t) ∈ clarke rate (x t))
    {a b : ℝ} (ha : T ≤ a) (hab : a ≤ b)
    (hFTC : ∀ u z, u ∈ Icc a b → z ∈ Icc a b → u ≤ z →
      (∫ t in u..z, v t) = x z - x u) :
    IntervalIntegrable (fun t => normSq (v t)) volume a b ∧
      (∫ t in a..b, normSq (v t)) = objective rate (x a) - objective rate (x b) := by
  obtain ⟨_, hLip⟩ := trajectory_lipschitz_of_integral_velocity rate T x v hx hvel hflow ha hab hFTC
  exact integral_energy_on_interval rate T x v hx hvel hflow ha hab hLip

#print axioms euclideanCovector_apply_self
#print axioms norm_sq_le_normSq
#print axioms ae_tangent_of_hasDerivAt
#print axioms ae_hasDerivAt_objective
#print axioms ae_hasDerivAt_energy
#print axioms ae_hasDerivAt_energy_on_tail
#print axioms lipschitzOnWith_objective_closedBall
#print axioms integral_energy_on_interval
#print axioms trajectory_lipschitz_of_integral_velocity
#print axioms integral_energy_of_integral_velocity

end
end MAIS.SelectionEnergy
