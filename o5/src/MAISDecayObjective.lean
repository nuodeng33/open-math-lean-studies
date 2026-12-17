module

public import MAISDecay
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-!
# The finite-group cross-entropy objective for MAIS A5
-/

open scoped BigOperators Topology
open Filter

namespace MAIS.Decay

variable {G : Type*} [Group G] [Fintype G]
variable {ι : Type*} [Fintype ι]

noncomputable section

/-- One example's cross-entropy for logits indexed by group elements. -/
def crossEntropy (z : G → ℝ) (label : G) : ℝ :=
  Real.log (∑ c, Real.exp (z c)) - z label

/-- Arithmetic mean over the full group input table. -/
def tableMean (f : G → G → ℝ) : ℝ :=
  (∑ a, ∑ b, f a b) / (Fintype.card G : ℝ) ^ 2

/-- Cross-entropy on the group multiplication task with the uniform full table. -/
def networkCrossEntropy (u v w : ι → G → ℝ) : ℝ :=
  tableMean fun a b => crossEntropy (networkLogits u v w a b) (a * b)

/-- The full A5 objective with ordinary squared Euclidean weight decay. -/
def decayObjective (rate : ℝ) (u v w : ι → G → ℝ) : ℝ :=
  networkCrossEntropy u v w + rate * networkSqNorm u v w

/-- The log-partition function after subtracting the mean logit. -/
def centeredLogPartition (z : G → ℝ) : ℝ :=
  Real.log (∑ c, Real.exp (center z c))

private theorem objective_card_pos : 0 < (Fintype.card G : ℝ) :=
  Nat.cast_pos.mpr Fintype.card_pos

private theorem objective_center_sum (z : G → ℝ) : (∑ c, center z c) = 0 := by
  unfold center mean
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ (ne_of_gt (objective_card_pos (G := G)))]
  exact sub_self _

theorem crossEntropy_eq_centered (z : G → ℝ) (label : G) :
    crossEntropy z label = centeredLogPartition z - center z label := by
  have hexp (c : G) : Real.exp (z c) = Real.exp (mean z) * Real.exp (center z c) := by
    rw [← Real.exp_add]
    unfold center
    congr 1
    ring
  have hpos : 0 < ∑ c, Real.exp (center z c) :=
    Finset.sum_pos (fun c _ => Real.exp_pos _) Finset.univ_nonempty
  unfold crossEntropy centeredLogPartition
  simp only [hexp, ← Finset.mul_sum]
  rw [Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp]
  unfold center
  ring

/-- Jensen's lower bound for the centered log-partition function.
The supporting-line inequality for the exponential is used term by term. -/
theorem log_card_le_centeredLogPartition (z : G → ℝ) :
    Real.log (Fintype.card G) ≤ centeredLogPartition z := by
  have hsum : (∑ c, (center z c + 1)) = (Fintype.card G : ℝ) := by
    simp [Finset.sum_add_distrib, objective_center_sum]
  have hexp : (Fintype.card G : ℝ) ≤ ∑ c, Real.exp (center z c) := by
    rw [← hsum]
    exact Finset.sum_le_sum (fun c _ => Real.add_one_le_exp _)
  exact (Real.log_le_log_iff objective_card_pos (lt_of_lt_of_le objective_card_pos hexp)).2 hexp

/-- A single nonzero centered coordinate makes the bound strict. -/
theorem log_card_lt_centeredLogPartition (z : G → ℝ) (h : ∃ c, center z c ≠ 0) :
    Real.log (Fintype.card G) < centeredLogPartition z := by
  obtain ⟨c, hc⟩ := h
  have hsum : (∑ c, (center z c + 1)) = (Fintype.card G : ℝ) := by
    simp [Finset.sum_add_distrib, objective_center_sum]
  have hexp : (Fintype.card G : ℝ) < ∑ c, Real.exp (center z c) := by
    rw [← hsum]
    exact Finset.sum_lt_sum (fun d _ => Real.add_one_le_exp (center z d))
      ⟨c, Finset.mem_univ c, Real.add_one_lt_exp hc⟩
  exact Real.log_lt_log objective_card_pos hexp

private theorem tableMean_const (x : ℝ) :
    tableMean (G := G) (fun _ _ => x) = x := by
  unfold tableMean
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, ← sq, mul_div_cancel_left₀]
  exact pow_ne_zero 2 (objective_card_pos (G := G)).ne'

omit [Group G] in
private theorem tableMean_mono {f g : G → G → ℝ} (h : ∀ a b, f a b ≤ g a b) :
    tableMean f ≤ tableMean g := by
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => h a b))

private theorem tableMean_lt {f g : G → G → ℝ} (h : ∀ a b, f a b ≤ g a b)
    (hst : ∃ a b, f a b < g a b) :
    tableMean f < tableMean g := by
  obtain ⟨a, b, hab⟩ := hst
  have hg : 0 < (Fintype.card G : ℝ) ^ 2 := pow_pos objective_card_pos 2
  apply (div_lt_div_iff_of_pos_right hg).2
  exact Finset.sum_lt_sum (fun a' _ => Finset.sum_le_sum (fun b' _ => h a' b'))
    ⟨a, Finset.mem_univ a, Finset.sum_lt_sum (fun b' _ => h a b') ⟨b, Finset.mem_univ b, hab⟩⟩

omit [Group G] in
private theorem tableMean_sub (f g : G → G → ℝ) :
    tableMean (fun a b => f a b - g a b) = tableMean f - tableMean g := by
  simp [tableMean, Finset.sum_sub_distrib, sub_div]

theorem networkCrossEntropy_eq_centered (u v w : ι → G → ℝ) :
    networkCrossEntropy u v w =
      tableMean (fun a b => centeredLogPartition (networkLogits u v w a b)) -
      networkCorrelation u v w := by
  simp_rw [networkCrossEntropy, crossEntropy_eq_centered]
  rw [tableMean_sub, network_correlation_eq_centered_logits]
  rfl

/-- The full-table cross-entropy is bounded below by the zero-logit value
minus the average correct-class centered logit. -/
theorem log_card_sub_correlation_le_networkCrossEntropy (u v w : ι → G → ℝ) :
    Real.log (Fintype.card G) - networkCorrelation u v w ≤ networkCrossEntropy u v w := by
  rw [networkCrossEntropy_eq_centered, sub_le_sub_iff_right, ← tableMean_const (G := G) (Real.log (Fintype.card G))]
  exact tableMean_mono (fun a b => log_card_le_centeredLogPartition (networkLogits u v w a b))

/-- The averaged bound is strict if any example has nonconstant logits. -/
theorem log_card_sub_correlation_lt_networkCrossEntropy (u v w : ι → G → ℝ)
    (h : ∃ a b c, center (networkLogits u v w a b) c ≠ 0) :
    Real.log (Fintype.card G) - networkCorrelation u v w < networkCrossEntropy u v w := by
  obtain ⟨a, b, c, hc⟩ := h
  rw [networkCrossEntropy_eq_centered, sub_lt_sub_iff_right, ← tableMean_const (G := G) (Real.log (Fintype.card G))]
  exact tableMean_lt (fun a' b' => log_card_le_centeredLogPartition (networkLogits u v w a' b'))
    ⟨a, b, log_card_lt_centeredLogPartition (networkLogits u v w a b) ⟨c, hc⟩⟩

theorem decayObjective_zero (rate : ℝ) :
    decayObjective (G := G) (ι := ι) rate 0 0 0 = Real.log (Fintype.card G) := by
  simp [decayObjective, networkCrossEntropy, crossEntropy, networkLogits, networkSqNorm,
    parameterSqNorm, sqNorm, tableMean_const]

omit [Group G] [Fintype G] in
/-- The finite-width, bias-free network is positively two-homogeneous. -/
theorem networkLogits_scale (u v w : ι → G → ℝ) {s : ℝ} (hs : 0 ≤ s) (a b c : G) :
    networkLogits (fun i x => s * u i x) (fun i x => s * v i x) (fun i x => s * w i x) a b c =
      s ^ 2 * networkLogits u v w a b c := by
  unfold networkLogits
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hgate : max 0 (s * u i a + s * v i b) = s * max 0 (u i a + v i b) := by
    rcases le_total 0 (u i a + v i b) with h | h
    · rw [max_eq_right h, ← mul_add, max_eq_right (mul_nonneg hs h)]
    · rw [max_eq_left h, ← mul_add, max_eq_left (mul_nonpos_of_nonneg_of_nonpos hs h), mul_zero]
  change s * w i c * max 0 (s * u i a + s * v i b) = _
  rw [hgate]
  ring

omit [Group G] in
/-- The squared Euclidean penalty is two-homogeneous. -/
theorem networkSqNorm_scale (u v w : ι → G → ℝ) (s : ℝ) :
    networkSqNorm (fun i x => s * u i x) (fun i x => s * v i x) (fun i x => s * w i x) =
      s ^ 2 * networkSqNorm u v w := by
  unfold networkSqNorm parameterSqNorm sqNorm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_pow, ← Finset.mul_sum, mul_add]

omit [Group G] in
theorem networkSqNorm_pos_of_weights_ne_zero (u v w : ι → G → ℝ)
    (h : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) : 0 < networkSqNorm u v w := by
  have hs (f : ι → G → ℝ) : 0 ≤ ∑ i, sqNorm (f i) :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hp (f : ι → G → ℝ) (hf : f ≠ 0) : 0 < ∑ i, sqNorm (f i) := by
    have he : ∃ i x, f i x ≠ 0 := by
      by_contra! hzero
      apply hf
      funext i x
      exact hzero i x
    obtain ⟨i, x, hx⟩ := he
    apply Finset.sum_pos' (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    exact ⟨i, Finset.mem_univ i, Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨x, Finset.mem_univ x, sq_pos_of_ne_zero hx⟩⟩
  unfold networkSqNorm parameterSqNorm
  simp only [Finset.sum_add_distrib]
  have hu := hs u
  have hv := hs v
  have hw := hs w
  rcases h with h | h | h <;> have hp' := hp _ h <;> linarith

/-- Any upper bound on the ratio gives the indicated global energy bound. -/
theorem decayObjective_lower_bound (rate L : ℝ) (u v w : ι → G → ℝ)
    (h : networkCorrelation u v w ≤ L * networkSqNorm u v w) :
    Real.log (Fintype.card G) + (rate - L) * networkSqNorm u v w ≤ decayObjective rate u v w := by
  have hce := log_card_sub_correlation_le_networkCrossEntropy u v w
  unfold decayObjective
  linarith

/-- At any positive rate dominating the correlation ratio, the origin beats
every nonzero network, including when the ratio bound is attained. -/
theorem decayObjective_zero_lt_of_bound {rate : ℝ} (hrate : 0 < rate) (u v w : ι → G → ℝ)
    (hbound : networkCorrelation u v w ≤ rate * networkSqNorm u v w)
    (hweights : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) :
    decayObjective (G := G) (ι := ι) rate 0 0 0 < decayObjective rate u v w := by
  rw [decayObjective_zero]
  by_cases hc : ∃ a b c, center (networkLogits u v w a b) c ≠ 0
  · have h := log_card_sub_correlation_lt_networkCrossEntropy u v w hc
    unfold decayObjective
    linarith
  · push_neg at hc
    have hcorr : networkCorrelation u v w = 0 := by
      simp [network_correlation_eq_centered_logits, hc]
    have hce := log_card_sub_correlation_le_networkCrossEntropy u v w
    have hp := mul_pos hrate (networkSqNorm_pos_of_weights_ne_zero u v w hweights)
    unfold decayObjective
    linarith

omit [Group G] in
private theorem hasDerivAt_crossEntropy_scale (z : G → ℝ) (label : G)
    (hg : 0 < (Fintype.card G : ℝ)) :
    HasDerivAt (fun t : ℝ => crossEntropy (fun c => t * z c) label) (-center z label) 0 := by
  have hExp (c : G) :
      HasDerivAt (fun t : ℝ => Real.exp (t * z c)) (z c) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => t * z c) (z c) 0 := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id (0 : ℝ)).mul_const (z c)
    simpa only [zero_mul, Real.exp_zero, one_mul] using hlin.exp
  have hSum : HasDerivAt (fun t : ℝ => ∑ c, Real.exp (t * z c)) (∑ c, z c) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ) (fun c _ => hExp c)
  have hAtZero : (∑ c : G, Real.exp (0 * z c)) = (Fintype.card G : ℝ) := by simp
  have hLog := hSum.log (by rw [hAtZero]; exact hg.ne')
  have h := hLog.sub ((hasDerivAt_id (0 : ℝ)).mul_const (z label))
  convert h using 1
  · funext t
    rfl
  · rw [hAtZero, one_mul]
    unfold center mean
    ring

/-- The smooth extension of the objective along a nonnegative squared
parameter scale. Its variable scales the logits and squared norm linearly. -/
def logitScaleObjective (rate : ℝ) (u v w : ι → G → ℝ) (t : ℝ) : ℝ :=
  tableMean (fun a b => crossEntropy (fun c => t * networkLogits u v w a b c) (a * b)) +
    t * (rate * networkSqNorm u v w)

theorem logitScaleObjective_eq_decayObjective (rate : ℝ) (u v w : ι → G → ℝ)
    {s : ℝ} (hs : 0 ≤ s) :
    logitScaleObjective rate u v w (s ^ 2) =
      decayObjective rate (fun i x => s * u i x) (fun i x => s * v i x) (fun i x => s * w i x) := by
  unfold logitScaleObjective decayObjective networkCrossEntropy
  have hlogits :
      networkLogits (fun i x => s * u i x) (fun i x => s * v i x) (fun i x => s * w i x) =
      (fun a b c => s ^ 2 * networkLogits u v w a b c) := by
    funext a b c
    exact networkLogits_scale u v w hs a b c
  rw [hlogits, networkSqNorm_scale]
  ring

theorem logitScaleObjective_zero (rate : ℝ) (u v w : ι → G → ℝ) :
    logitScaleObjective rate u v w 0 = decayObjective (G := G) (ι := ι) rate 0 0 0 := by
  change _ = decayObjective rate (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
  simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] using
    logitScaleObjective_eq_decayObjective rate u v w (s := 0) le_rfl

/-- First variation of the actual cross-entropy plus penalty at zero logits. -/
theorem hasDerivAt_logitScaleObjective (rate : ℝ) (u v w : ι → G → ℝ) :
    HasDerivAt (logitScaleObjective rate u v w)
      (rate * networkSqNorm u v w - networkCorrelation u v w) 0 := by
  have hRow (a : G) : HasDerivAt
      (fun t : ℝ => ∑ b, crossEntropy (fun c => t * networkLogits u v w a b c) (a * b))
      (∑ b, -center (networkLogits u v w a b) (a * b)) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ) (fun b _ =>
      hasDerivAt_crossEntropy_scale _ _ objective_card_pos)
  have hTable :
      HasDerivAt (fun t : ℝ => ∑ a, ∑ b, crossEntropy (fun c => t * networkLogits u v w a b c) (a * b))
        (∑ a, ∑ b, -center (networkLogits u v w a b) (a * b)) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ) (fun a _ => hRow a)
  have h := (hTable.div_const ((Fintype.card G : ℝ) ^ 2)).add
    ((hasDerivAt_id (0 : ℝ)).mul_const (rate * networkSqNorm u v w))
  convert h using 1
  · funext t
    rfl
  · rw [network_correlation_eq_centered_logits]
    simp only [Finset.sum_neg_distrib, one_mul, neg_div]
    ring

/-- Whenever a direction has correlation greater than its decay penalty,
all sufficiently small positive squared scales strictly improve on the origin. -/
theorem decayObjective_improves_at_small_scales {rate : ℝ} (u v w : ι → G → ℝ)
    (h : rate * networkSqNorm u v w < networkCorrelation u v w) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      decayObjective rate (fun i x => Real.sqrt t * u i x)
        (fun i x => Real.sqrt t * v i x) (fun i x => Real.sqrt t * w i x) <
        decayObjective (G := G) (ι := ι) rate 0 0 0 := by
  have hSlope := (hasDerivAt_logitScaleObjective rate u v w).tendsto_slope_zero_right
  have hNeg := hSlope.eventually (gt_mem_nhds (sub_neg.mpr h))
  filter_upwards [self_mem_nhdsWithin, hNeg] with t ht htneg
  have htpos : 0 < t := ht
  have hdiff : logitScaleObjective rate u v w t < logitScaleObjective rate u v w 0 := by
    apply sub_neg.mp
    exact (smul_neg_iff_of_pos_left (inv_pos.mpr htpos)).mp (by simpa using htneg)
  rw [← logitScaleObjective_eq_decayObjective rate u v w (Real.sqrt_nonneg t),
    Real.sq_sqrt htpos.le, ← logitScaleObjective_zero rate u v w]
  exact hdiff

/-- The origin is a global minimizer exactly when the decay rate bounds
all network correlation ratios. -/
theorem decayObjective_zero_minimum_iff {rate : ℝ} :
    (∀ u v w : ι → G → ℝ, decayObjective (G := G) (ι := ι) rate 0 0 0 ≤ decayObjective rate u v w) ↔
      ∀ u v w : ι → G → ℝ, networkCorrelation u v w ≤ rate * networkSqNorm u v w := by
  constructor
  · intro h u v w
    by_contra! hbad
    obtain ⟨t, ht⟩ := (decayObjective_improves_at_small_scales u v w hbad).exists
    exact (not_lt_of_ge (h _ _ _)) ht
  · intro h u v w
    have hLower := decayObjective_lower_bound rate rate u v w (h u v w)
    simpa [decayObjective_zero] using hLower

/-- At positive width, the origin is a global minimizer precisely when
the decay rate bounds the one-neuron ratio at every parameter choice. -/
theorem decayObjective_zero_minimum_iff_single [Nonempty ι] {rate : ℝ} :
    (∀ u v w : ι → G → ℝ, decayObjective (G := G) (ι := ι) rate 0 0 0 ≤ decayObjective rate u v w) ↔
      ∀ u v w : G → ℝ, correlation u v w ≤ rate * parameterSqNorm u v w :=
  decayObjective_zero_minimum_iff.trans (network_bound_iff rate)

/-- The sharp universal sufficient decay rate gives a unique minimizer
at zero, including at the boundary. -/
theorem decayObjective_zero_lt_of_universal_le {rate : ℝ} (hRate : universalBound G ≤ rate)
    (u v w : ι → G → ℝ) (hweights : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) :
    decayObjective (G := G) (ι := ι) rate 0 0 0 < decayObjective rate u v w := by
  have hpos : 0 < universalBound G := by
    unfold universalBound
    positivity
  have hNorm := networkSqNorm_pos_of_weights_ne_zero u v w hweights
  apply decayObjective_zero_lt_of_bound (hpos.trans_le hRate) u v w _ hweights
  exact (network_correlation_le_universal u v w).trans (mul_le_mul_of_nonneg_right hRate hNorm.le)

/-- On a group with an index-two subgroup the universal constant is the
exact global minimizer threshold at every positive width. -/
theorem decayObjective_index_two_threshold [Nonempty ι] (H : Subgroup G) (hH : H.index = 2)
    (rate : ℝ) :
    (∀ u v w : ι → G → ℝ, decayObjective (G := G) (ι := ι) rate 0 0 0 ≤ decayObjective rate u v w) ↔
      universalBound G ≤ rate := by
  constructor
  · intro h
    obtain ⟨u, v, w, hp, he⟩ := network_index_two_sign_witness (ι := ι) H hH
    have hBound := decayObjective_zero_minimum_iff.mp h u v w
    rw [he] at hBound
    exact le_of_mul_le_mul_right hBound hp
  · intro h u v w
    by_cases hweights : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0
    · exact (decayObjective_zero_lt_of_universal_le h u v w hweights).le
    · push_neg at hweights
      obtain ⟨rfl, rfl, rfl⟩ := hweights
      exact le_rfl

omit [Group G] in
/-- The correct class appears among the exponentials in the denominator. -/
theorem crossEntropy_nonneg (z : G → ℝ) (label : G) : 0 ≤ crossEntropy z label := by
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun c => Real.exp (z c)) (fun c _ => (Real.exp_pos (z c)).le) (Finset.mem_univ label)
  have hlog := (Real.log_le_log_iff (Real.exp_pos (z label))
    ((Real.exp_pos (z label)).trans_le h)).2 h
  rw [Real.log_exp] at hlog
  exact sub_nonneg.mpr hlog

abbrev WeightTriple (ι G : Type*) := (ι → G → ℝ) × (ι → G → ℝ) × (ι → G → ℝ)

omit [Group G] in
private theorem continuous_networkSqNorm :
    Continuous (fun p : WeightTriple ι G => networkSqNorm p.1 p.2.1 p.2.2) := by
  unfold networkSqNorm parameterSqNorm sqNorm
  fun_prop

private theorem continuous_decayObjective (rate : ℝ) :
    Continuous (fun p : WeightTriple ι G => decayObjective rate p.1 p.2.1 p.2.2) := by
  have hlogits (a b c : G) :
      Continuous (fun p : WeightTriple ι G => networkLogits p.1 p.2.1 p.2.2 a b c) := by
    unfold networkLogits
    fun_prop
  have hce (a b : G) :
      Continuous (fun p : WeightTriple ι G => crossEntropy (networkLogits p.1 p.2.1 p.2.2 a b) (a * b)) := by
    unfold crossEntropy
    apply Continuous.sub _ (hlogits a b (a * b))
    exact (continuous_finsetSum Finset.univ (fun c _ => Real.continuous_exp.comp (hlogits a b c))).log
      (fun p => (Finset.sum_pos (fun c _ => Real.exp_pos _) Finset.univ_nonempty).ne')
  unfold decayObjective networkCrossEntropy tableMean
  exact ((continuous_finsetSum Finset.univ (fun a _ =>
    continuous_finsetSum Finset.univ (fun b _ => hce a b))).div_const _).add
    (continuous_const.mul continuous_networkSqNorm)

omit [Group G] in
private theorem coordinate_sq_le_networkSqNorm (u v w : ι → G → ℝ) (i : ι) (x : G) :
    (u i x) ^ 2 ≤ networkSqNorm u v w ∧
      (v i x) ^ 2 ≤ networkSqNorm u v w ∧ (w i x) ^ 2 ≤ networkSqNorm u v w := by
  have hsingle (f : ι → G → ℝ) : (f i x) ^ 2 ≤ ∑ j, sqNorm (f j) := by
    apply le_trans (Finset.single_le_sum (s := Finset.univ)
      (fun j _ => sq_nonneg (f i j)) (Finset.mem_univ x))
    exact Finset.single_le_sum (s := Finset.univ)
      (fun j _ => Finset.sum_nonneg (fun y _ => sq_nonneg (f j y))) (Finset.mem_univ i)
  have hs (f : ι → G → ℝ) : 0 ≤ ∑ j, sqNorm (f j) :=
    Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun y _ => sq_nonneg (f j y)))
  unfold networkSqNorm parameterSqNorm
  simp only [Finset.sum_add_distrib]
  constructor
  · linarith [hsingle u, hs v, hs w]
  constructor
  · linarith [hsingle v, hs u, hs w]
  · linarith [hsingle w, hs u, hs v]

private def constantWeights (x : ℝ) : WeightTriple ι G :=
  (fun _ _ => x, fun _ _ => x, fun _ _ => x)

omit [Group G] in
private theorem weights_mem_box_of_sqNorm_le {R : ℝ} (hR : 0 ≤ R) (p : WeightTriple ι G)
    (h : networkSqNorm p.1 p.2.1 p.2.2 ≤ R) :
    p ∈ Set.Icc (constantWeights (-(Real.sqrt R)))
      (constantWeights (Real.sqrt R)) := by
  have bound {x : ℝ} (hx : x ^ 2 ≤ R) : -(Real.sqrt R) ≤ x ∧ x ≤ Real.sqrt R := by
    apply abs_le.mp
    apply (Real.le_sqrt (abs_nonneg _) hR).2
    simpa only [sq_abs] using hx
  have hcoord (i : ι) (x : G) :=
    coordinate_sq_le_networkSqNorm p.1 p.2.1 p.2.2 i x
  constructor
  · exact ⟨fun i x => (bound ((hcoord i x).1.trans h)).1,
      fun i x => (bound ((hcoord i x).2.1.trans h)).1,
      fun i x => (bound ((hcoord i x).2.2.trans h)).1⟩
  · exact ⟨fun i x => (bound ((hcoord i x).1.trans h)).2,
      fun i x => (bound ((hcoord i x).2.1.trans h)).2,
      fun i x => (bound ((hcoord i x).2.2.trans h)).2⟩

/-- Positive weight decay makes every sublevel set of the objective compact. -/
theorem isCompact_decayObjective_sublevel {rate : ℝ} (hRate : 0 < rate) (K : ℝ) :
    IsCompact {p : WeightTriple ι G | decayObjective rate p.1 p.2.1 p.2.2 ≤ K} := by
  let R := max 0 (K / rate)
  have hR : 0 ≤ R := le_max_left _ _
  have hbox : IsCompact (Set.Icc (constantWeights (ι := ι) (G := G) (-(Real.sqrt R)))
      (constantWeights (Real.sqrt R))) := isCompact_Icc
  refine hbox.of_isClosed_subset (isClosed_le (continuous_decayObjective rate) continuous_const) ?_
  intro p hp
  apply weights_mem_box_of_sqNorm_le hR
  have hce : 0 ≤ networkCrossEntropy p.1 p.2.1 p.2.2 := by
    unfold networkCrossEntropy tableMean
    exact div_nonneg (Finset.sum_nonneg (fun a _ => Finset.sum_nonneg
      (fun b _ => crossEntropy_nonneg _ _))) (sq_nonneg _)
  change networkCrossEntropy p.1 p.2.1 p.2.2 + rate * networkSqNorm p.1 p.2.1 p.2.2 ≤ K at hp
  apply le_trans _ (le_max_right _ _)
  apply (le_div_iff₀ hRate).2
  linarith

/-- Every positive decay rate has a global minimizer. -/
theorem exists_decayObjective_minimizer {rate : ℝ} (hRate : 0 < rate) :
    ∃ u v w : ι → G → ℝ,
      ∀ u' v' w' : ι → G → ℝ, decayObjective rate u v w ≤ decayObjective rate u' v' w' := by
  let F : WeightTriple ι G → ℝ := fun p => decayObjective rate p.1 p.2.1 p.2.2
  let K := F (0, 0, 0)
  let cut : Set (WeightTriple ι G) := {p | F p ≤ K}
  have hnonempty : cut.Nonempty := ⟨(0, 0, 0), by change K ≤ K; exact le_rfl⟩
  have hcompact : IsCompact cut := isCompact_decayObjective_sublevel hRate K
  have hcon : ContinuousOn F cut := (continuous_decayObjective rate).continuousOn
  obtain ⟨p, hp, hm⟩ := hcompact.exists_isMinOn hnonempty hcon
  have hmin := isMinOn_iff.mp hm
  refine ⟨p.1, p.2.1, p.2.2, fun u v w => ?_⟩
  change F p ≤ F (u, v, w)
  by_cases h : (u, v, w) ∈ cut
  · exact hmin (u, v, w) h
  · exact (show F p ≤ K from hp).trans
      (le_of_not_ge (show ¬ F (u, v, w) ≤ K from h))

/-- Below any violating direction's ratio, the global minimum is attained
at nonzero weights. -/
theorem exists_nonzero_decayObjective_minimizer {rate : ℝ} (hRate : 0 < rate)
    (h : ∃ u v w : ι → G → ℝ, rate * networkSqNorm u v w < networkCorrelation u v w) :
    ∃ u v w : ι → G → ℝ,
      (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) ∧
        ∀ u' v' w' : ι → G → ℝ, decayObjective rate u v w ≤ decayObjective rate u' v' w' := by
  obtain ⟨u, v, w, hdir⟩ := h
  obtain ⟨t, ht⟩ := (decayObjective_improves_at_small_scales u v w hdir).exists
  obtain ⟨u', v', w', hmin⟩ := exists_decayObjective_minimizer (ι := ι) (G := G) hRate
  refine ⟨u', v', w', ?_, hmin⟩
  by_contra! hzero
  obtain ⟨rfl, rfl, rfl⟩ := hzero
  exact (not_lt_of_ge (hmin _ _ _)) ht

omit [Group G] in
theorem center_scale (z : G → ℝ) (t : ℝ) (c : G) :
    center (fun x => t * z x) c = t * center z c := by
  unfold center mean
  rw [← Finset.mul_sum]
  ring

/-- The centered correct-class logit average is positively two-homogeneous. -/
theorem networkCorrelation_scale (u v w : ι → G → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    networkCorrelation (fun i x => s * u i x) (fun i x => s * v i x) (fun i x => s * w i x) =
      s ^ 2 * networkCorrelation u v w := by
  have hlogits :
      networkLogits (fun i x => s * u i x) (fun i x => s * v i x) (fun i x => s * w i x) =
      (fun a b c => s ^ 2 * networkLogits u v w a b c) := by
    funext a b c
    exact networkLogits_scale u v w hs a b c
  rw [network_correlation_eq_centered_logits, network_correlation_eq_centered_logits, hlogits]
  simp only [center_scale, ← Finset.mul_sum, mul_div_assoc]

theorem continuous_networkCorrelation :
    Continuous (fun p : WeightTriple ι G => networkCorrelation p.1 p.2.1 p.2.2) := by
  unfold networkCorrelation correlation center mean
  fun_prop

omit [Group G] in
private theorem isCompact_weightUnitSphere :
    IsCompact {p : WeightTriple ι G | networkSqNorm p.1 p.2.1 p.2.2 = 1} := by
  have hbox : IsCompact (Set.Icc (constantWeights (ι := ι) (G := G) (-(Real.sqrt 1)))
      (constantWeights (Real.sqrt 1))) := isCompact_Icc
  refine hbox.of_isClosed_subset (isClosed_eq continuous_networkSqNorm continuous_const) ?_
  intro p hp
  apply weights_mem_box_of_sqNorm_le (by norm_num)
  exact (show networkSqNorm p.1 p.2.1 p.2.2 = 1 from hp).le

private theorem normalized_weights (u v w : ι → G → ℝ) (hp : 0 < networkSqNorm u v w) :
    let s := (Real.sqrt (networkSqNorm u v w))⁻¹
    networkSqNorm (fun i x => s * u i x) (fun i x => s * v i x) (fun i x => s * w i x) = 1 ∧
      networkCorrelation (fun i x => s * u i x) (fun i x => s * v i x) (fun i x => s * w i x) =
        networkCorrelation u v w / networkSqNorm u v w := by
  let s := (Real.sqrt (networkSqNorm u v w))⁻¹
  have hs : 0 ≤ s := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hsq : s ^ 2 = (networkSqNorm u v w)⁻¹ := by
    dsimp [s]
    rw [inv_pow, Real.sq_sqrt hp.le]
  change
    networkSqNorm (fun i x => s * u i x) (fun i x => s * v i x) (fun i x => s * w i x) = 1 ∧
      networkCorrelation (fun i x => s * u i x) (fun i x => s * v i x) (fun i x => s * w i x) =
        networkCorrelation u v w / networkSqNorm u v w
  rw [networkSqNorm_scale, networkCorrelation_scale u v w hs, hsq, inv_mul_cancel₀ hp.ne']
  simp only [true_and]
  rw [div_eq_inv_mul]

/-- The variational ratio has an attained maximum at each positive width. -/
theorem exists_greatest_networkRatio [Nonempty ι] :
    ∃ L : ℝ, IsGreatest {r : ℝ | ∃ u v w : ι → G → ℝ,
      0 < networkSqNorm u v w ∧ r = networkCorrelation u v w / networkSqNorm u v w} L := by
  let norm := fun p : WeightTriple ι G => networkSqNorm p.1 p.2.1 p.2.2
  let corr := fun p : WeightTriple ι G => networkCorrelation p.1 p.2.1 p.2.2
  let S : Set (WeightTriple ι G) := {p | norm p = 1}
  have hone : (fun (_ : ι) (_ : G) => (1 : ℝ)) ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    intro h
    have h' := congrFun (congrFun h i) (1 : G)
    norm_num at h'
  have hp := networkSqNorm_pos_of_weights_ne_zero (fun (_ : ι) (_ : G) => 1) 0 0 (Or.inl hone)
  let s := (Real.sqrt (networkSqNorm (fun (_ : ι) (_ : G) => 1) 0 0))⁻¹
  have hS : S.Nonempty := ⟨((fun _ _ => s * 1), (fun _ _ => s * 0), (fun _ _ => s * 0)),
    (normalized_weights (fun (_ : ι) (_ : G) => 1) 0 0 hp).1⟩
  have hcompact : IsCompact S := isCompact_weightUnitSphere
  have hcontinuous : ContinuousOn corr S := continuous_networkCorrelation.continuousOn
  obtain ⟨p, hp, hmax⟩ := hcompact.exists_isMaxOn hS hcontinuous
  have hnorm : norm p = 1 := hp
  have hmax' := isMaxOn_iff.mp hmax
  refine ⟨corr p, ⟨p.1, p.2.1, p.2.2, ?_, ?_⟩, ?_⟩
  · change 0 < norm p
    rw [hnorm]
    norm_num
  · change corr p = corr p / norm p
    rw [hnorm, div_one]
  · rintro _ ⟨u, v, w, hn, rfl⟩
    let s := (Real.sqrt (networkSqNorm u v w))⁻¹
    let q : WeightTriple ι G := (fun i x => s * u i x, fun i x => s * v i x, fun i x => s * w i x)
    have hq := normalized_weights u v w hn
    have hqS : q ∈ S := hq.1
    have hqratio : corr q = networkCorrelation u v w / networkSqNorm u v w := hq.2
    rw [← hqratio]
    exact hmax' q hqS

/-- The exact decay threshold is the greatest attainable single-neuron ratio. -/
def decayThreshold (G : Type*) [Group G] [Fintype G] : ℝ :=
  sSup {r : ℝ | ∃ u v w : G → ℝ,
    0 < parameterSqNorm u v w ∧ r = correlation u v w / parameterSqNorm u v w}

theorem decayThreshold_isGreatest :
    IsGreatest {r : ℝ | ∃ u v w : G → ℝ,
      0 < parameterSqNorm u v w ∧ r = correlation u v w / parameterSqNorm u v w} (decayThreshold G) := by
  obtain ⟨L, hL⟩ := exists_greatest_networkRatio (ι := Unit) (G := G)
  have hSet :
      {r : ℝ | ∃ u v w : G → ℝ, 0 < parameterSqNorm u v w ∧ r = correlation u v w / parameterSqNorm u v w} =
        {r : ℝ | ∃ u v w : Unit → G → ℝ,
          0 < networkSqNorm u v w ∧ r = networkCorrelation u v w / networkSqNorm u v w} := by
    ext r
    constructor
    · rintro ⟨u, v, w, hn, he⟩
      exact ⟨fun _ => u, fun _ => v, fun _ => w,
        by simpa [networkSqNorm, networkCorrelation] using And.intro hn he⟩
    · rintro ⟨u, v, w, hn, he⟩
      exact ⟨u (), v (), w (), by simpa [networkSqNorm, networkCorrelation] using And.intro hn he⟩
  unfold decayThreshold
  rw [hSet, hL.csSup_eq]
  exact hL

theorem decayThreshold_le_iff_single_bound (rate : ℝ) :
    decayThreshold G ≤ rate ↔
      ∀ u v w : G → ℝ, correlation u v w ≤ rate * parameterSqNorm u v w := by
  have hmax := decayThreshold_isGreatest (G := G)
  constructor
  · intro h u v w
    by_cases hw : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0
    · have lift_ne (f : G → ℝ) (hf : f ≠ 0) : (fun _ : Unit => f) ≠ 0 :=
        fun hzero => hf (congrFun hzero ())
      have hp : 0 < parameterSqNorm u v w := by
        simpa [networkSqNorm] using networkSqNorm_pos_of_weights_ne_zero (ι := Unit)
          (fun _ => u) (fun _ => v) (fun _ => w) (hw.imp (lift_ne u) (Or.imp (lift_ne v) (lift_ne w)))
      apply (div_le_iff₀ hp).1
      exact (hmax.2 ⟨u, v, w, hp, rfl⟩).trans h
    · push_neg at hw
      obtain ⟨rfl, rfl, rfl⟩ := hw
      simp [correlation, parameterSqNorm, sqNorm]
  · intro h
    obtain ⟨u, v, w, hp, he⟩ := hmax.1
    rw [he]
    exact (div_le_iff₀ hp).2 (h u v w)

/-- At every positive width, the origin minimizes the exact A5 objective
precisely at and above the attained single-neuron threshold. -/
theorem decayObjective_exact_threshold [Nonempty ι] (rate : ℝ) :
    (∀ u v w : ι → G → ℝ, decayObjective (G := G) (ι := ι) rate 0 0 0 ≤ decayObjective rate u v w) ↔
      decayThreshold G ≤ rate :=
  decayObjective_zero_minimum_iff_single.trans (decayThreshold_le_iff_single_bound rate).symm

/-- At and above the threshold, zero is the only minimum for positive rates. -/
theorem decayObjective_exact_threshold_unique [Nonempty ι] {rate : ℝ} (hRate : 0 < rate)
    (hL : decayThreshold G ≤ rate) (u v w : ι → G → ℝ) (hweights : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) :
    decayObjective (G := G) (ι := ι) rate 0 0 0 < decayObjective rate u v w := by
  apply decayObjective_zero_lt_of_bound hRate u v w _ hweights
  exact (network_bound_iff rate).2 ((decayThreshold_le_iff_single_bound rate).1 hL) u v w

/-- Every positive rate below the exact threshold has a nonzero global minimum. -/
theorem decayObjective_subcritical_minimizer [Nonempty ι] {rate : ℝ} (hRate : 0 < rate)
    (hL : rate < decayThreshold G) :
    ∃ u v w : ι → G → ℝ, (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) ∧
      ∀ u' v' w' : ι → G → ℝ, decayObjective rate u v w ≤ decayObjective rate u' v' w' := by
  apply exists_nonzero_decayObjective_minimizer hRate
  by_contra! hDir
  apply (not_le_of_gt hL)
  exact (decayThreshold_le_iff_single_bound rate).2 ((network_bound_iff rate).1 hDir)

/-- The universal correlation bound bounds the exact objective threshold. -/
theorem decayThreshold_le_universal : decayThreshold G ≤ universalBound G :=
  (decayThreshold_le_iff_single_bound _).2 correlation_le_universal

/-- With an index-two subgroup, the universal bound equals the exact threshold. -/
theorem decayThreshold_eq_universal_of_index_two (H : Subgroup G) (hH : H.index = 2) :
    decayThreshold G = universalBound G := by
  apply le_antisymm decayThreshold_le_universal
  obtain ⟨u, v, w, hp, he⟩ := index_two_sign_witness H hH
  apply decayThreshold_isGreatest.2
  exact ⟨u, v, w, hp, (eq_div_iff hp.ne').2 he.symm⟩

/-- On any nontrivial group an identity-gated neuron has positive
correlation, hence the exact threshold is positive. -/
theorem decayThreshold_pos [Nontrivial G] : 0 < decayThreshold G := by
  classical
  let u : G → ℝ := fun a => if a = 1 then 1 else -1
  let w : G → ℝ := fun a => if a = 1 then 1 else 0
  have hg : 1 < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.one_lt_card (α := G)
  have hw : center w 1 = 1 - 1 / Fintype.card G := by
    simp [center, mean, w]
  have hterm (a b : G) :
      center w (a * b) * max 0 (u a + u b) =
        if a = 1 ∧ b = 1 then 2 * center w 1 else 0 := by
    by_cases ha : a = 1 <;> by_cases hb : b = 1
    · subst a
      subst b
      simp [u]
      ring
    · simp [u, ha, hb]
    · simp [u, ha, hb]
    · simp [u, ha, hb]
  have hcorr : 0 < correlation u u w := by
    unfold correlation
    simp only [hterm, hw]
    have hsum (a : G) :
        (∑ b : G, if a = 1 ∧ b = 1 then 2 * (1 - 1 / Fintype.card G : ℝ) else 0) =
          if a = 1 then 2 * (1 - 1 / Fintype.card G : ℝ) else 0 := by
      by_cases ha : a = 1 <;> simp [ha]
    rw [show (∑ a : G, ∑ b : G,
      if a = 1 ∧ b = 1 then 2 * (1 - 1 / Fintype.card G : ℝ) else 0) =
      2 * (1 - 1 / Fintype.card G : ℝ) by
        simp_rw [hsum]
        simp]
    apply div_pos _ (pow_pos objective_card_pos 2)
    apply mul_pos (by norm_num)
    exact sub_pos.mpr ((div_lt_iff₀ objective_card_pos).2 (by simpa using hg))
  have hUpper := (decayThreshold_le_iff_single_bound (decayThreshold G)).1 le_rfl u u w
  by_contra! hn
  have hNorm : 0 ≤ parameterSqNorm u u w := by
    unfold parameterSqNorm sqNorm
    positivity
  exact (not_le_of_gt hcorr) (hUpper.trans (mul_nonpos_of_nonpos_of_nonneg hn hNorm))

end

#print axioms crossEntropy_eq_centered
#print axioms log_card_sub_correlation_le_networkCrossEntropy
#print axioms log_card_sub_correlation_lt_networkCrossEntropy
#print axioms networkLogits_scale
#print axioms networkSqNorm_scale
#print axioms decayObjective_lower_bound
#print axioms decayObjective_zero_lt_of_bound
#print axioms hasDerivAt_logitScaleObjective
#print axioms decayObjective_improves_at_small_scales
#print axioms decayObjective_zero_minimum_iff
#print axioms decayObjective_zero_minimum_iff_single
#print axioms decayObjective_zero_lt_of_universal_le
#print axioms decayObjective_index_two_threshold

#print axioms crossEntropy_nonneg
#print axioms isCompact_decayObjective_sublevel
#print axioms exists_decayObjective_minimizer
#print axioms exists_nonzero_decayObjective_minimizer

#print axioms networkCorrelation_scale
#print axioms exists_greatest_networkRatio
#print axioms decayThreshold_isGreatest
#print axioms decayObjective_exact_threshold
#print axioms decayObjective_exact_threshold_unique
#print axioms decayObjective_subcritical_minimizer

#print axioms decayThreshold_le_universal
#print axioms decayThreshold_eq_universal_of_index_two
#print axioms decayThreshold_pos

end MAIS.Decay
