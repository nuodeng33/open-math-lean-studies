module

public import BorderZeroLimit
public import LimitCompactness

@[expose] public section

/-! Exact positive cluster point for physical distant-node solutions (no
assumption of a bounded last weight, or of old positive entries). -/
open Matrix Polynomial Filter Topology
open scoped BigOperators

namespace IE28
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def oneSpectrum (A : Matrix ι ι ℝ) : Prop :=
  A.charpoly = (X-1)^Fintype.card ι

theorem oneSpectrum_one : oneSpectrum (1 : Matrix ι ι ℝ) := by
  unfold oneSpectrum
  rw [← Matrix.diagonal_one,Matrix.charpoly_diagonal]
  simp

theorem oneSpectrum_iff_shift (A : Matrix ι ι ℝ) :
    oneSpectrum A ↔ (A - 1).charpoly = X ^ Fintype.card ι := by
  have hI : Matrix.scalar ι (1 : ℝ) = 1 := map_one _
  unfold oneSpectrum
  rw [← hI,Matrix.charpoly_sub_scalar,map_one]
  constructor
  · intro h
    rw [h,Polynomial.pow_comp,Polynomial.sub_comp,Polynomial.X_comp,Polynomial.one_comp,add_sub_cancel_right]
  · intro h
    have H := congrArg (fun p : ℝ[X] => p.comp (X-1)) h
    simp only [Polynomial.comp_assoc,Polynomial.add_comp,Polynomial.X_comp,
      Polynomial.one_comp,sub_add_cancel,Polynomial.comp_X,Polynomial.pow_comp] at H
    exact H

theorem oneSpectrum_closed {κ : Type*} {l : Filter κ} [l.NeBot]
    {M : κ → Matrix ι ι ℝ} {A : Matrix ι ι ℝ}
    (hM : Tendsto M l (𝓝 A)) (h : ∀ᶠ k in l, oneSpectrum (M k)) :
    oneSpectrum A := by
  apply (oneSpectrum_iff_shift _).mpr
  exact zero_charpoly_closed (hM.sub tendsto_const_nhds)
    (h.mono fun _ h => (oneSpectrum_iff_shift _).mp h)

theorem oneSpectrum_det {A : Matrix ι ι ℝ} (h : oneSpectrum A) : A.det = 1 := by
  have hA : A.charpoly = (1 : Matrix ι ι ℝ).charpoly := h.trans oneSpectrum_one.symm
  have H := congrArg (Polynomial.eval 0) hA
  simp only [Matrix.eval_charpoly,map_zero,zero_sub,Matrix.det_neg,Matrix.det_one,mul_one] at H
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (H.trans (mul_one _).symm)

theorem K_border_forces_old (c w : ι → ℝ) (b : ℝ)
    (h : oneSpectrum (diagonal (distantWeights w b) * distantBlock (physicalK c) c 1 0)) :
    b*(1+(Fintype.card ι : ℝ)) = 1 ∧ oneSpectrum (diagonal w * physicalK c) := by
  have hD (z : ℝ) : Matrix.charpoly (Matrix.of fun _ _ : Unit => z) = X-C z := by
    unfold Matrix.charpoly
    rw [Matrix.det_eq_elem_of_subsingleton _ (),Matrix.charmatrix_apply_eq]
    rfl
  unfold oneSpectrum at *
  rw [weighted_border_zero,Matrix.charpoly_fromBlocks_zero₁₂,hD,Fintype.card_sum,Fintype.card_unit] at h
  let x := b*(1+(Fintype.card ι : ℝ))
  change (diagonal w*physicalK c).charpoly * (X-C x) = (X-1)^(Fintype.card ι+1) at h
  have hx : x = 1 := by
    have hh := congrArg (Polynomial.eval x) h
    simp only [Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,
      sub_self,mul_zero,Polynomial.eval_pow,Polynomial.eval_one] at hh
    exact sub_eq_zero.mp ((pow_eq_zero_iff (by omega)).mp hh.symm)
  refine ⟨hx,?_⟩
  rw [hx,Polynomial.C_1,pow_succ] at h
  exact mul_right_cancel₀ (by simpa using Polynomial.X_sub_C_ne_zero (1 : ℝ)) h

set_option maxHeartbeats 800000 in
theorem K_border_seq_cluster (c : ι → ℝ)
    (hm : ∀ s : Set ι, s.Nonempty → principalMinor (physicalK c) s ≠ 0)
    (t : ℕ → ℝ) (d : ℕ → ι → ℝ) (b : ℕ → ℝ)
    (ht : Tendsto t atTop (𝓝 0))
    (hp : ∀ k i, 0 ≤ d k i) (hb : ∀ k, 0 ≤ b k)
    (hs : ∀ᶠ k : ℕ in atTop,
      oneSpectrum (diagonal (distantWeights (d k) (b k))*distantBlock (physicalK c) c 1 (t k))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ι → ℝ,
      (∀ i, 0 < w i) ∧ oneSpectrum (diagonal w * physicalK c) ∧
      Tendsto (d ∘ φ) atTop (𝓝 w) ∧
      Tendsto (b ∘ φ) atTop (𝓝 ((1+(Fintype.card ι : ℝ))⁻¹)) := by
  classical
  let A := distantBlock (physicalK c) c 1
  let e := fun k => distantWeights (d k) (b k)
  have hA : Tendsto (A ∘ t) atTop (𝓝 (A 0)) :=
    (distantBlock_continuousAt_zero (physicalK c) c 1).tendsto.comp ht
  have hAmin (s : Set (ι ⊕ Unit)) (_ : s.Nonempty) : principalMinor (A 0) s ≠ 0 := by
    unfold A
    rw [distant_minor_at_zero]
    refine mul_ne_zero ?_ ?_
    · by_cases H : (oldSlice s).Nonempty
      · exact hm _ H
      · rw [Set.not_nonempty_iff_eq_empty.mp H,principalMinor_empty]
        exact one_ne_zero
    · split_ifs <;> positivity
  have he (k : ℕ) (i : ι ⊕ Unit) : 0 ≤ e k i := by cases i with
    | inl i => exact hp k i
    | inr _ => exact hb k
  obtain ⟨B,hB⟩ := bounded_row_weights_of_rev_limits hA hAmin he (q := fun k =>
      (1 : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ).charpolyRev.coeff k) (fun k => by
        apply tendsto_const_nhds.congr'
        filter_upwards [hs] with j hj
        have H : (diagonal (e j)*A (t j)).charpoly =
            (1 : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ).charpoly := hj.trans oneSpectrum_one.symm
        change (1 : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ).charpolyRev.coeff k =
          (diagonal (e j)*A (t j)).charpolyRev.coeff k
        rw [← Matrix.reverse_charpoly,← Matrix.reverse_charpoly,H])
  have hb' : ∀ᶠ k : ℕ in atTop, e k ∈ Metric.closedBall 0 B := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using hB
  obtain ⟨w,_,φ,hφ,hlim⟩ := (isCompact_closedBall (0 : (ι ⊕ Unit) → ℝ) B).tendsto_subseq' hb'.frequently
  have hAlim := hA.comp hφ.tendsto_atTop
  have heφ : ∀ᶠ k : ℕ in atTop, ∀ i, 0 ≤ e (φ k) i := Eventually.of_forall fun k i => he (φ k) i
  have hD : Tendsto (fun k => (diagonal (e (φ k))*A (t (φ k))).det) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hφ.tendsto_atTop.eventually hs] with k hk
    exact (oneSpectrum_det hk).symm
  have hpw := positive_limit_of_det_limit hAlim heφ hlim one_ne_zero hD
  let old : ι → ℝ := fun i => w (.inl i)
  let last : ℝ := w (.inr ())
  have hE : distantWeights old last = w := by funext i; cases i <;> rfl
  have hM : Tendsto (fun k => diagonal (e (φ k))*A (t (φ k))) atTop (𝓝 (diagonal w*A 0)) := by
    have H : Continuous (fun p : ((ι ⊕ Unit) → ℝ) × Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ =>
      diagonal p.1 * p.2) := continuous_fst.matrix_diagonal.matrix_mul continuous_snd
    exact H.continuousAt.tendsto.comp (hlim.prodMk_nhds hAlim)
  have hh := oneSpectrum_closed hM (hφ.tendsto_atTop.eventually hs)
  rw [← hE] at hh
  obtain ⟨hLast,hOld⟩ := K_border_forces_old c old last hh
  have hl : last = (1+(Fintype.card ι : ℝ))⁻¹ := by
    have hx : (1+(Fintype.card ι : ℝ)) ≠ 0 := by positivity
    rw [← one_div]
    apply (eq_div_iff hx).mpr
    exact hLast
  refine ⟨φ,hφ,old,(fun i => hpw (.inl i)),hOld,?_,?_⟩
  · rw [tendsto_pi_nhds]
    intro i
    exact (continuous_apply (.inl i)).continuousAt.tendsto.comp hlim
  · rw [← hl]
    exact (continuous_apply (.inr ())).continuousAt.tendsto.comp hlim

#print axioms IE28.K_border_seq_cluster

end
end IE28
