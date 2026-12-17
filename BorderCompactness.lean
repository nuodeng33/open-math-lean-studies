module

public import BorderZeroLimit

@[expose] public section

/-! The positive all-branch no-escape lemma preceding the implicit-function
argument in IE28 §2. No convergent subsequence is assumed. -/
open Matrix Polynomial Filter Topology
open scoped BigOperators

namespace IE28
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem trace_weighted_distantBlock (A : Matrix ι ι ℝ) (c d : ι → ℝ) (g t b : ℝ) :
    trace (diagonal (distantWeights d b) * distantBlock A c g t) =
      (∑ i, d i * (A i i - t*distantV c t i)) + b * (g + ∑ i, distantV c t i) := by
  simp [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Fintype.sum_sum_type,
    distantBlock, distantWeights, Matrix.sub_apply]

omit [Fintype ι] [DecidableEq ι] in
private theorem distantV_limit (c : ι → ℝ) (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 0)) (i : ι) :
    Tendsto (fun k => distantV c (t k) i) atTop (𝓝 1) := by
  have h : ContinuousAt (fun z : ℝ => distantV c z i) 0 :=
    (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).inv₀ (by simp)
  have h' := h.tendsto.comp ht
  have he : ((fun z : ℝ => distantV c z i) ∘ t) = (fun k => distantV c (t k) i) := by rfl
  rw [he] at h'
  simpa only [distantV, zero_mul, sub_zero, inv_one] using h' 

theorem bounded_border_last [Nonempty ι] (A : Matrix ι ι ℝ) (c : ι → ℝ)
    (d : ℕ → ι → ℝ) (b t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 0))
    (hd : ∀ k, ‖d k‖ ≤ 1) (hb : ∀ k, 0 ≤ b k)
    (hzero : ∀ᶠ k : ℕ in atTop,
      (diagonal (distantWeights (d k) (b k)) * distantBlock A c 0 (t k)).charpoly =
        X ^ Fintype.card (ι ⊕ Unit)) :
    ∃ B : ℝ, ∀ᶠ k : ℕ in atTop, b k ≤ B := by
  let N : ℝ := Fintype.card ι
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hs0 : Tendsto (fun k => ∑ i, distantV c (t k) i) atTop (𝓝 N) := by
    simpa [N] using tendsto_finsetSum Finset.univ
      (fun i _ => distantV_limit c t ht i)
  have hs := hs0.eventually (lt_mem_nhds (show N/2 < N by linarith))
  have ht0 : ∀ᶠ k : ℕ in atTop, ∀ i : ι, |t k * distantV c (t k) i| < 1 := by
    rw [eventually_all]
    intro i
    have H : Tendsto (fun k => |t k * distantV c (t k) i|) atTop (𝓝 0) := by
      simpa only [zero_mul, abs_zero] using (ht.mul (distantV_limit c t ht i)).abs
    exact H.eventually (gt_mem_nhds zero_lt_one)
  refine ⟨(∑ i : ι, (|A i i| + 1)) / (N/2), ?_⟩
  filter_upwards [hzero, hs, ht0] with k hZ hS hT
  let M := diagonal (distantWeights (d k) (b k)) * distantBlock A c 0 (t k)
  have htr : M.trace = 0 := by
    rw [Matrix.trace_eq_neg_charpoly_coeff, show M.charpoly = _ from hZ]
    simp [Polynomial.coeff_X_pow, Fintype.card_sum]
  have hsum : (∑ i, d k i * (A i i - t k*distantV c (t k) i)) +
      b k * ∑ i, distantV c (t k) i = 0 := by
    simpa only [M, trace_weighted_distantBlock, zero_add] using htr
  apply (le_div_iff₀ (by linarith : 0 < N/2)).mpr
  calc
    b k * (N/2) ≤ b k * ∑ i, distantV c (t k) i := mul_le_mul_of_nonneg_left hS.le (hb k)
    _ = -(∑ i, d k i * (A i i - t k*distantV c (t k) i)) := by linarith only [hsum]
    _ ≤ |∑ i, d k i * (A i i - t k*distantV c (t k) i)| := neg_le_abs _
    _ ≤ ∑ i, |d k i * (A i i - t k*distantV c (t k) i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (|A i i| + 1) := by
      apply Finset.sum_le_sum
      intro i _
      have hdi : |d k i| ≤ 1 := by
        rw [← Real.norm_eq_abs]
        exact (norm_le_pi_norm (d k) i).trans (hd k)
      have hti := (hT i).le
      rw [abs_mul]
      calc
        |d k i| * |A i i - t k*distantV c (t k) i| ≤ 1 * |A i i - t k*distantV c (t k) i| :=
          mul_le_mul_of_nonneg_right hdi (abs_nonneg _)
        _ ≤ |A i i| + 1 := by
          rw [one_mul]
          exact (abs_sub _ _).trans (add_le_add (le_refl _) hti)

theorem normalized_distant_L_convergence [Nonempty ι]
    (c : ι → ℝ) (d : ℕ → ι → ℝ) (b t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 0))
    (hd0 : ∀ k i, 0 ≤ d k i) (hn : ∀ k, ‖d k‖ = 1) (hb0 : ∀ k, 0 ≤ b k)
    (hzero : ∀ᶠ k : ℕ in atTop,
      (diagonal (distantWeights (d k) (b k)) * distantBlock (ordinaryL c) c 0 (t k)).charpoly =
        X ^ Fintype.card (ι ⊕ Unit))
    (hminors : ∀ s : Set ι, s.Nonempty → s ≠ Set.univ → principalMinor (ordinaryL c) s ≠ 0)
    (hold : ∀ p : ι → ℝ, (∀ i, 0 < p i) →
      (diagonal p * ordinaryL c).charpoly = X ^ Fintype.card ι → ∃ a, ∀ i, p i = a) :
    Tendsto (fun k => (d k, b k)) atTop (𝓝 ((1 : ι → ℝ), (0 : ℝ))) := by
  obtain ⟨B, hB⟩ := bounded_border_last (ordinaryL c) c d b t ht
    (fun k => (hn k).le) hb0 hzero
  apply tendsto_of_subseq_tendsto
  intro ns hns
  let S := Metric.closedBall (0 : ι → ℝ) 1 ×ˢ Set.Icc (0 : ℝ) B
  have hS : IsCompact S := (isCompact_closedBall _ _).prod isCompact_Icc
  have hs : ∀ᶠ k : ℕ in atTop, (d (ns k), b (ns k)) ∈ S := by
    filter_upwards [hns.eventually hB] with k hk
    exact ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using (hn (ns k)).le, ⟨hb0 _,hk⟩⟩
  obtain ⟨p, _, ms, hms, hlim⟩ := hS.tendsto_subseq' hs.frequently
  have hidx := hns.comp hms.tendsto_atTop
  have hdel := continuous_fst.continuousAt.tendsto.comp hlim
  have hbel := continuous_snd.continuousAt.tendsto.comp hlim
  obtain ⟨hp2,hp1⟩ := normalized_old_border_limit c (d ∘ ns ∘ ms) (b ∘ ns ∘ ms) (t ∘ ns ∘ ms)
    p.1 p.2 (ht.comp hidx) hdel hbel (fun k i => hd0 _ i) (fun k => hn _)
    (hidx.eventually hzero) hminors hold
  exact ⟨ms, by rw [← hp1, ← hp2]; exact hlim⟩

#print axioms IE28.bounded_border_last
#print axioms IE28.normalized_distant_L_convergence

end
end IE28
