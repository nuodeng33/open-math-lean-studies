module

public import BorderCompactness

@[expose] public section

/-! §2 all-branch asymptotic in the actual unnormalized node coordinates:
given positive nilpotent row scales, normalize by any fixed old entry. -/
open Matrix Polynomial Filter Topology
open scoped BigOperators

namespace IE28
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem zero_charpoly_smul (A : Matrix ι ι ℝ) (r : ℝ)
    (hA : A.charpoly = X ^ Fintype.card ι) :
    (r • A).charpoly = X ^ Fintype.card ι := by
  have hN : A ^ Fintype.card ι = 0 := by
    have h := Matrix.aeval_self_charpoly A
    rw [hA] at h
    simpa using h
  exact sub_eq_zero.mp
    (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent
      (⟨Fintype.card ι, by rw [smul_pow, hN, smul_zero]⟩ : IsNilpotent (r • A))).eq_zero

theorem physical_distant_L_normalize (c : ι → ℝ) (d : ℕ → ι → ℝ) (e t : ℕ → ℝ)
    (i₀ : ι) (ht : Tendsto t atTop (𝓝 0))
    (ht0 : ∀ᶠ k : ℕ in atTop, 0 < t k)
    (hd : ∀ k i, 0 < d k i) (he : ∀ k, 0 < e k)
    (hzero : ∀ᶠ k : ℕ in atTop,
        (diagonal (distantWeights (d k) (e k)) * ordinaryL (distantNodes c (t k))).charpoly =
          X ^ Fintype.card (ι ⊕ Unit))
    (hminors : ∀ s : Set ι, s.Nonempty → s ≠ Set.univ → principalMinor (ordinaryL c) s ≠ 0)
    (hold : ∀ p : ι → ℝ, (∀ i, 0 < p i) →
      (diagonal p * ordinaryL c).charpoly = X ^ Fintype.card ι → ∃ a, ∀ i, p i = a) :
    (∀ i, Tendsto (fun k => d k i / d k i₀) atTop (𝓝 1)) ∧
      Tendsto (fun k => t k * e k / d k i₀) atTop (𝓝 0) := by
  letI : Nonempty ι := ⟨i₀⟩
  let r : ℕ → ℝ := fun k => ‖d k‖⁻¹
  let p : ℕ → ι → ℝ := fun k => r k • d k
  let b : ℕ → ℝ := fun k => r k * (max (t k) 0 * e k)
  have hnd (k : ℕ) : 0 < ‖d k‖ := by
    refine norm_pos_iff.mpr ?_
    intro h
    exact (hd k i₀).ne' (congrFun h i₀)
  have hr (k : ℕ) : 0 < r k := inv_pos.mpr (hnd k)
  have hpb (k : ℕ) (i : ι) : 0 ≤ p k i := mul_nonneg (hr k).le (hd k i).le
  have hpn (k : ℕ) : ‖p k‖ = 1 := by
    change ‖‖d k‖⁻¹ • d k‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hnd k).le), inv_mul_cancel₀ (hnd k).ne']
  have hbb (k : ℕ) : 0 ≤ b k := mul_nonneg (hr k).le (mul_nonneg (le_max_right _ _) (he k).le)
  have hq : ∀ᶠ k : ℕ in atTop,
      (diagonal (distantWeights (p k) (b k)) * distantBlock (ordinaryL c) c 0 (t k)).charpoly =
        X ^ Fintype.card (ι ⊕ Unit) := by
    filter_upwards [hzero, ht0, ht.eventually (eventually_distant_guards c)] with k hz htk hg
    have H : diagonal (distantWeights (d k) (e k)) * ordinaryL (distantNodes c (t k)) =
        diagonal (distantWeights (d k) (t k * e k)) * distantBlock (ordinaryL c) c 0 (t k) := by
      rw [ordinary_distantBlock c htk.ne' hg]
      have H := scaled_distantBlock (ordinaryL c) c (d k) 0 (t k) (t k * e k) htk.ne'
      rw [mul_comm (t k), mul_div_cancel_right₀ _ htk.ne', mul_comm (e k)] at H
      exact H
    have hw : distantWeights (p k) (b k) = r k • distantWeights (d k) (t k * e k) := by
      funext i
      cases i <;> simp [p, b, distantWeights, max_eq_left htk.le]
    rw [hw, Matrix.diagonal_smul, Matrix.smul_mul, ← H]
    exact zero_charpoly_smul _ _ hz
  have H := normalized_distant_L_convergence c p b t ht hpb hpn hbb hq hminors hold
  have hp : Tendsto p atTop (𝓝 (1 : ι → ℝ)) := continuous_fst.continuousAt.tendsto.comp H
  have hb : Tendsto b atTop (𝓝 0) := continuous_snd.continuousAt.tendsto.comp H
  have hv (i : ι) : Tendsto (fun k => p k i) atTop (𝓝 1) :=
    (continuous_apply i).continuousAt.tendsto.comp hp
  constructor
  · intro i
    have h := (hv i).div (hv i₀) one_ne_zero
    rw [div_self one_ne_zero] at h
    refine h.congr (fun k => ?_)
    change r k * d k i / (r k * d k i₀) = _
    field_simp [(hr k).ne', (hd k i₀).ne']
  · have h := hb.div (hv i₀) one_ne_zero
    rw [zero_div] at h
    refine h.congr' ?_
    filter_upwards [ht0] with k hk
    change (r k * (max (t k) 0 * e k)) / (r k * d k i₀) = _
    rw [max_eq_left hk.le]
    field_simp [(hr k).ne', (hd k i₀).ne']

#print axioms IE28.physical_distant_L_normalize

end
end IE28
