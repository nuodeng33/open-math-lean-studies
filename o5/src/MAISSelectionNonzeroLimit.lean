module

public import MAISSelectionRadial
public import MAISSelectionSupport
public import MAISSelectionEndpoint

@[expose] public section

/-!
# O5: nonzero critical endpoints give convergent character weights

The parameter path is assumed to converge. The normalization uses the uniform
quadratic norm on the actual centered logit table on `G × G × G`.
-/

open Filter
open scoped BigOperators Topology

namespace MAIS.SelectionNonzeroLimit

noncomputable section

open MAIS.Decay (center mean networkLogits)
open SelectionRadial (Params rawLogits clarke centeredLogits_nonzero_of_critical)
open SelectionSupport (classWeight characterPairing)

variable {G I : Type*} [Group G] [Fintype G] [Fintype I]

abbrev LogitTable (G : Type*) := G → G → G → ℝ

omit [Group G] in
def centeredLogits (p : Params I G) : LogitTable G := fun a b c => center (rawLogits p a b) c

omit [Group G] in
/-- The norm for the uniform inner product on `G³`. -/
def logitNorm (v : LogitTable G) : ℝ :=
  Real.sqrt ((∑ a, ∑ b, ∑ c, (v a b c) ^ 2) / (Fintype.card G : ℝ) ^ 3)

omit [Group G] in
def normalize (v : LogitTable G) : LogitTable G := fun a b c => v a b c / logitNorm v

omit [Group G] in
theorem continuous_centeredLogits : Continuous (centeredLogits (I := I) (G := G)) := by
  refine continuous_pi fun a => continuous_pi fun b => continuous_pi fun c => ?_
  unfold centeredLogits center mean rawLogits networkLogits
  fun_prop

omit [Group G] [Fintype G] in
private theorem continuous_entry (a b c : G) : Continuous (fun v : LogitTable G => v a b c) :=
  (continuous_apply c).comp ((continuous_apply b).comp (continuous_apply a))

omit [Group G] in
theorem continuous_logitNorm : Continuous (logitNorm (G := G)) := by
  unfold logitNorm
  fun_prop

theorem logitNorm_pos {v : LogitTable G} (hv : v ≠ 0) : 0 < logitNorm v := by
  have h_entry : ∃ a b c, v a b c ≠ 0 := by
    by_contra! hz
    exact hv (funext fun a => funext fun b => funext fun c => hz a b c)
  obtain ⟨a, b, c, h⟩ := h_entry
  have hc : 0 < ∑ c', (v a b c') ^ 2 :=
    Finset.sum_pos' (fun c _ => sq_nonneg (v a b c)) ⟨c, Finset.mem_univ _, sq_pos_of_ne_zero h⟩
  have hb : 0 < ∑ b', ∑ c', (v a b' c') ^ 2 :=
    Finset.sum_pos' (fun _ _ => by positivity) ⟨b, Finset.mem_univ _, hc⟩
  have ha : 0 < ∑ a', ∑ b', ∑ c', (v a' b' c') ^ 2 :=
    Finset.sum_pos' (fun _ _ => by positivity) ⟨a, Finset.mem_univ _, hb⟩
  exact Real.sqrt_pos.2 (div_pos ha (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _))

/-- The normalization has unit norm in the uniform inner product. -/
theorem logitNorm_normalize {v : LogitTable G} (hv : v ≠ 0) : logitNorm (normalize v) = 1 := by
  have hsq : logitNorm v ^ 2 =
      (∑ a, ∑ b, ∑ c, (v a b c) ^ 2) / (Fintype.card G : ℝ) ^ 3 :=
    Real.sq_sqrt (by positivity)
  have hpos := logitNorm_pos hv
  calc
    _ = Real.sqrt (((∑ a, ∑ b, ∑ c, (v a b c) ^ 2) / (Fintype.card G : ℝ) ^ 3) /
          logitNorm v ^ 2) := by
      nth_rw 1 [logitNorm]
      simp_rw [normalize, div_pow, ← Finset.sum_div]
      rw [div_right_comm]
    _ = _ := by rw [← hsq, div_self (pow_ne_zero _ hpos.ne'), Real.sqrt_one]

theorem continuousAt_normalize {v : LogitTable G} (hv : v ≠ 0) :
    ContinuousAt normalize v := by
  refine continuousAt_pi.mpr fun a => continuousAt_pi.mpr fun b => continuousAt_pi.mpr fun c => ?_
  exact (continuous_entry a b c).continuousAt.div continuous_logitNorm.continuousAt
    (logitNorm_pos hv).ne'

/-- A nonzero critical parameter has a nonzero centered logit table. -/
theorem centeredLogits_ne_zero {rate : ℝ} (hrate : 0 < rate) {p : Params I G}
    (hp : p ≠ 0) (hcrit : 0 ∈ clarke rate p) : centeredLogits p ≠ 0 := by
  obtain ⟨a, b, c, h⟩ := centeredLogits_nonzero_of_critical hrate p hp hcrit
  exact fun hz => h (congrFun (congrFun (congrFun hz a) b) c)

/-- The normalization denominators are eventually positive along the convergent path. -/
theorem eventually_logitNorm_pos_of_nonzero_critical {T : Type*} {l : Filter T}
    {p : T → Params I G} {p₀ : Params I G} {rate : ℝ}
    (hrate : 0 < rate) (hp₀ : p₀ ≠ 0) (hcrit : 0 ∈ clarke rate p₀)
    (hp : Tendsto p l (𝓝 p₀)) : ∀ᶠ t in l, 0 < logitNorm (centeredLogits (p t)) := by
  have h : Tendsto (fun t => logitNorm (centeredLogits (p t))) l
      (𝓝 (logitNorm (centeredLogits p₀))) :=
    (continuous_logitNorm.tendsto (centeredLogits p₀)).comp
      ((continuous_centeredLogits.tendsto p₀).comp hp)
  exact h.eventually_const_lt (logitNorm_pos (centeredLogits_ne_zero hrate hp₀ hcrit))

/-- The normalized actual centered logits converge at every nonzero Clarke-critical limit. -/
theorem tendsto_normalized_of_nonzero_critical {T : Type*} {l : Filter T}
    {p : T → Params I G} {p₀ : Params I G} {rate : ℝ}
    (hrate : 0 < rate) (hp₀ : p₀ ≠ 0) (hcrit : 0 ∈ clarke rate p₀)
    (hp : Tendsto p l (𝓝 p₀)) :
    Tendsto (fun t => normalize (centeredLogits (p t))) l
      (𝓝 (normalize (centeredLogits p₀))) :=
  (continuousAt_normalize (centeredLogits_ne_zero hrate hp₀ hcrit)).tendsto.comp
    ((continuous_centeredLogits.tendsto p₀).comp hp)

/-- Direction convergence also holds in the uniform `L²` distance. -/
theorem tendsto_normalized_distance_of_nonzero_critical {T : Type*} {l : Filter T}
    {p : T → Params I G} {p₀ : Params I G} {rate : ℝ}
    (hrate : 0 < rate) (hp₀ : p₀ ≠ 0) (hcrit : 0 ∈ clarke rate p₀)
    (hp : Tendsto p l (𝓝 p₀)) :
    Tendsto (fun t => logitNorm (normalize (centeredLogits (p t)) - normalize (centeredLogits p₀))) l
      (𝓝 0) := by
  have h := (tendsto_normalized_of_nonzero_critical hrate hp₀ hcrit hp).sub
    (tendsto_const_nhds (x := normalize (centeredLogits p₀)))
  rw [sub_self] at h
  have hz : logitNorm (0 : LogitTable G) = 0 := by simp [logitNorm]
  simpa only [hz, Function.comp_def] using (continuous_logitNorm.tendsto (0 : LogitTable G)).comp h

/-- Pairing with a fixed character is continuous in the actual uniform table. -/
theorem continuous_characterPairing (χ : G → ℂ) :
    Continuous (fun v : LogitTable G => characterPairing v χ) := by
  have h (a b c : G) : Continuous (fun v : LogitTable G => (v a b c : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_entry a b c)
  unfold characterPairing
  fun_prop

/-- The normalized grouped weights of the threshold detector. -/
def spectralWeight {J K : Type*} [Fintype J] [DecidableEq K]
    (classOf : J → K) (χ : J → G → ℂ) (v : LogitTable G) (k : K) : ℝ :=
  classWeight classOf (fun j => characterPairing v (χ j)) (logitNorm v) k

theorem continuousAt_spectralWeight {J K : Type*} [Fintype J] [DecidableEq K]
    (classOf : J → K) (χ : J → G → ℂ) (k : K) {v : LogitTable G} (hv : v ≠ 0) :
    ContinuousAt (fun u => spectralWeight classOf χ u k) v := by
  unfold spectralWeight classWeight
  have h (j : J) : ContinuousAt (fun u : LogitTable G => ‖characterPairing u (χ j)‖ / logitNorm u) v :=
    (continuous_characterPairing (χ j)).continuousAt.norm.div continuous_logitNorm.continuousAt
      (logitNorm_pos hv).ne'
  fun_prop

/-- Every class weight converges at the same limit, using the finite character pairings. -/
theorem tendsto_spectralWeight_of_nonzero_critical {T J K : Type*} [Fintype J] [DecidableEq K]
    {l : Filter T} {p : T → Params I G} {p₀ : Params I G} {rate : ℝ}
    (classOf : J → K) (χ : J → G → ℂ) (k : K)
    (hrate : 0 < rate) (hp₀ : p₀ ≠ 0) (hcrit : 0 ∈ clarke rate p₀)
    (hp : Tendsto p l (𝓝 p₀)) :
    Tendsto (fun t => spectralWeight classOf χ (centeredLogits (p t)) k) l
      (𝓝 (spectralWeight classOf χ (centeredLogits p₀) k)) :=
  (continuousAt_spectralWeight classOf χ k (centeredLogits_ne_zero hrate hp₀ hcrit)).tendsto.comp
    ((continuous_centeredLogits.tendsto p₀).comp hp)

/-- With finitely many classes, the actual key set stabilizes away from equality
with any limiting class weight. -/
theorem eventually_keySet_of_nonzero_critical {T J K : Type*} [Fintype J] [Finite K] [DecidableEq K]
    {l : Filter T} {p : T → Params I G} {p₀ : Params I G} {rate ε : ℝ}
    (classOf : J → K) (χ : J → G → ℂ)
    (hrate : 0 < rate) (hp₀ : p₀ ≠ 0) (hcrit : 0 ∈ clarke rate p₀)
    (hp : Tendsto p l (𝓝 p₀)) (hε : ∀ k, spectralWeight classOf χ (centeredLogits p₀) k ≠ ε) :
    ∀ᶠ t in l, {k | ε ≤ spectralWeight classOf χ (centeredLogits (p t)) k} =
      {k | ε ≤ spectralWeight classOf χ (centeredLogits p₀) k} :=
  SelectionEndpoint.eventually_keySet_eq _ _ _
    (fun k => tendsto_spectralWeight_of_nonzero_critical classOf χ k hrate hp₀ hcrit hp) hε

#print axioms continuous_centeredLogits
#print axioms continuous_logitNorm
#print axioms logitNorm_normalize
#print axioms centeredLogits_ne_zero
#print axioms eventually_logitNorm_pos_of_nonzero_critical
#print axioms tendsto_normalized_of_nonzero_critical
#print axioms tendsto_normalized_distance_of_nonzero_critical
#print axioms tendsto_spectralWeight_of_nonzero_critical
#print axioms eventually_keySet_of_nonzero_critical

end

end MAIS.SelectionNonzeroLimit
