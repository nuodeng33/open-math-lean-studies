module

public import BorderPersistence

@[expose] public section

/-! The compactness limb of §2: if maximum-old-normalized positive row
weights along a receding-site sequence converge, the new rescaled weight
must tend to zero and the old weights to one, under the old induction
hypothesis. No assertion yet that those near the graph are unique. -/
open Matrix Polynomial Filter Topology
open scoped BigOperators

namespace IE28
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem charpoly_eq_Xpow_of_rev_eq_one (A : Matrix ι ι ℝ)
    (hA : A.charpolyRev = 1) : A.charpoly = X ^ Fintype.card ι := by
  ext k
  by_cases hk : k ≤ Fintype.card ι
  · have hh := congrArg (fun p : ℝ[X] => p.coeff (Fintype.card ι - k)) hA
    change A.charpolyRev.coeff (Fintype.card ι - k) = (1 : ℝ[X]).coeff _ at hh
    rw [← A.reverse_charpoly, Polynomial.coeff_reverse, Matrix.charpoly_natDegree_eq_dim,
      Polynomial.revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hk] at hh
    rw [hh, Polynomial.coeff_one, Polynomial.coeff_X_pow]
    by_cases h : k = Fintype.card ι
    · simp [h]
    · have h' := Nat.ne_of_gt (Nat.sub_pos_of_lt (lt_of_le_of_ne hk h))
      simp [h, h']
  · have hn := Nat.lt_of_not_ge hk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      ((Matrix.charpoly_natDegree_eq_dim A).symm ▸ hn), Polynomial.coeff_X_pow]
    simp [Nat.ne_of_gt hn]

theorem zero_charpoly_closed {κ : Type*} {l : Filter κ} [l.NeBot]
    {M : κ → Matrix ι ι ℝ} {A : Matrix ι ι ℝ}
    (hM : Tendsto M l (𝓝 A))
    (hn : ∀ᶠ k in l, (M k).charpoly = X ^ Fintype.card ι) :
    A.charpoly = X ^ Fintype.card ι := by
  apply charpoly_eq_Xpow_of_rev_eq_one
  ext q
  have H : ∀ᶠ k in l, (M k).charpolyRev.coeff q = (1 : ℝ[X]).coeff q := by
    filter_upwards [hn] with k hk
    rw [← Matrix.reverse_charpoly, hk]
    rw [← mul_one ((X : ℝ[X]) ^ Fintype.card ι), Polynomial.reverse_X_pow_mul]
    simpa only [map_one] using congrArg (fun p : ℝ[X] => p.coeff q) (Polynomial.reverse_C (1 : ℝ))
  exact tendsto_nhds_unique ((continuous_rev_coeff q).continuousAt.tendsto.comp hM)
    (tendsto_const_nhds.congr' (H.mono (fun _ h => h.symm)))

theorem weighted_border_zero (A : Matrix ι ι ℝ) (c w : ι → ℝ) (b g : ℝ) :
    diagonal (distantWeights w b) * distantBlock A c g 0 =
      fromBlocks (diagonal w * A) 0 (Matrix.of fun _ _ => b)
        (Matrix.of fun _ _ => b * (g + (Fintype.card ι : ℝ))) := by
  rw [distantBlock_zero]
  ext i j
  cases i <;> cases j <;> simp [Matrix.diagonal_mul, distantWeights]

theorem L_zero_border_forces_old [Nonempty ι] (A : Matrix ι ι ℝ) (c w : ι → ℝ) (b : ℝ)
    (h : (diagonal (distantWeights w b) * distantBlock A c 0 0).charpoly =
      X ^ Fintype.card (ι ⊕ Unit)) :
    b = 0 ∧ (diagonal w * A).charpoly = X ^ Fintype.card ι := by
  have hD (z : ℝ) : Matrix.charpoly (Matrix.of fun _ _ : Unit => z) = X - C z := by
    unfold Matrix.charpoly
    rw [Matrix.det_eq_elem_of_subsingleton _ (), Matrix.charmatrix_apply_eq]
    rfl
  rw [weighted_border_zero, Matrix.charpoly_fromBlocks_zero₁₂, hD, zero_add,
    Fintype.card_sum, Fintype.card_unit] at h
  have ht := congrArg (fun P : ℝ[X] => P.eval (b * (Fintype.card ι : ℝ))) h
  have hz : (b * (Fintype.card ι : ℝ)) ^ (Fintype.card ι + 1) = 0 := by
    simpa using ht.symm
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hb : b = 0 := by
    by_contra hn
    exact pow_ne_zero _ (mul_ne_zero hn hcard) hz
  refine ⟨hb, ?_⟩
  rw [hb, zero_mul, map_zero, sub_zero, pow_succ] at h
  exact mul_right_cancel₀ Polynomial.X_ne_zero h

theorem normalized_old_border_limit [Nonempty ι] (c : ι → ℝ) (d : ℕ → ι → ℝ)
    (b t : ℕ → ℝ) (w : ι → ℝ) (b₀ : ℝ)
    (ht : Tendsto t atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 w)) (hb : Tendsto b atTop (𝓝 b₀))
    (hd0 : ∀ k i, 0 ≤ d k i) (hn : ∀ k, ‖d k‖ = 1)
    (hzero : ∀ᶠ k : ℕ in atTop,
      (diagonal (distantWeights (d k) (b k)) * distantBlock (ordinaryL c) c 0 (t k)).charpoly =
        X ^ Fintype.card (ι ⊕ Unit))
    (hminors : ∀ s : Set ι, s.Nonempty → s ≠ Set.univ → principalMinor (ordinaryL c) s ≠ 0)
    (hold : ∀ p : ι → ℝ, (∀ i, 0 < p i) →
      (diagonal p * ordinaryL c).charpoly = X ^ Fintype.card ι → ∃ a, ∀ i, p i = a) :
    b₀ = 0 ∧ w = 1 := by
  have hwgt : Tendsto (fun k => distantWeights (d k) (b k)) atTop (𝓝 (distantWeights w b₀)) := by
    rw [tendsto_pi_nhds]
    intro i
    cases i with
    | inl j => exact (continuous_apply j).continuousAt.tendsto.comp hd
    | inr j => exact hb
  have hwB := (distantBlock_continuousAt_zero (ordinaryL c) c 0).tendsto.comp ht
  have H : Continuous (fun p : ((ι ⊕ Unit) → ℝ) × Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ =>
      diagonal p.1 * p.2) := continuous_fst.matrix_diagonal.matrix_mul continuous_snd
  have hwM := H.continuousAt.tendsto.comp (hwgt.prodMk_nhds hwB)
  obtain ⟨hz, ho⟩ := L_zero_border_forces_old _ _ _ _ (zero_charpoly_closed hwM hzero)
  have hw0 (i : ι) : 0 ≤ w i :=
    ge_of_tendsto ((continuous_apply i).continuousAt.tendsto.comp hd) (Eventually.of_forall (fun k => hd0 k i))
  have hw1 : ‖w‖ = 1 := tendsto_nhds_unique
    (continuous_norm.continuousAt.tendsto.comp hd)
    (tendsto_const_nhds.congr (fun k => (hn k).symm))
  have hwnz : ∃ i, w i ≠ 0 := by
    by_contra! hc
    have h : w = 0 := funext hc
    simp [h] at hw1
  have hpos := positive_of_proper_minors (ordinaryL c) w hw0 hwnz hminors ho
  obtain ⟨a, ha⟩ := hold w hpos ho
  have hh : w = fun _ => a := funext ha
  have hab : |a| = 1 := by rwa [hh, pi_norm_const, Real.norm_eq_abs] at hw1
  have hapos : 0 ≤ a := (ha (Classical.choice ‹Nonempty ι›)) ▸ hw0 _
  exact ⟨hz, funext (fun i => (ha i).trans (by rwa [abs_of_nonneg hapos] at hab))⟩

#print axioms IE28.zero_charpoly_closed
#print axioms IE28.normalized_old_border_limit

end
end IE28
