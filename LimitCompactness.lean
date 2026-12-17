module

public import SupportMinor
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Algebra.Polynomial.Eval.Degree

@[expose] public section

open Matrix Polynomial Filter Topology

namespace IE28
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Y : Type*} [TopologicalSpace Y]

private theorem continuous_prod_coeff {J : Type*} (s : Finset J) (p : J → Y → ℝ[X])
    (hp : ∀ i ∈ s, ∀ k, Continuous (fun y => (p i y).coeff k)) (k : ℕ) :
    Continuous (fun y => ((∏ i ∈ s, p i y)).coeff k) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simpa only [Finset.prod_empty] using
      (continuous_const : Continuous (fun _ : Y => (1 : ℝ[X]).coeff k))
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Polynomial.coeff_mul]
    apply continuous_finsetSum
    intro a _
    exact (hp i (Finset.mem_insert_self _ _) a.1).mul
      (ih (fun j hj => hp j (Finset.mem_insert_of_mem hj)) a.2)

theorem continuous_rev_coeff (k : ℕ) :
    Continuous (fun A : Matrix ι ι ℝ => A.charpolyRev.coeff k) := by
  classical
  simp only [Matrix.charpolyRev, Matrix.det_apply, Polynomial.finsetSum_coeff]
  apply continuous_finsetSum
  intro σ _
  simp only [Polynomial.coeff_smul]
  apply Continuous.const_smul
  apply continuous_prod_coeff
  intro j _ a
  rw [show (fun A : Matrix ι ι ℝ => ((1 - (X : ℝ[X]) • A.map Polynomial.C) (σ j) j).coeff a) =
      fun A => (((1 : Matrix ι ι ℝ[X]) (σ j) j) - X * Polynomial.C (A (σ j) j)).coeff a from rfl]
  cases a with
  | zero =>
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero, sub_zero]
    exact continuous_const
  | succ a =>
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_mul]
    apply continuous_const.sub
    by_cases ha : a = 0
    · simpa [Polynomial.coeff_C, ha] using
        (continuous_id.matrix_elem (σ j) j :
          Continuous (fun A : Matrix ι ι ℝ => A (σ j) j))
    · simpa [Polynomial.coeff_C, ha] using (continuous_const :
        Continuous (fun _ : Matrix ι ι ℝ => (0 : ℝ)))

theorem charpolyRev_smul (r : ℝ) (A : Matrix ι ι ℝ) :
    (r • A).charpolyRev = A.charpolyRev.comp (C r * X) := by
  let F : ℝ[X] →+* ℝ[X] := Polynomial.eval₂RingHom C (C r * X)
  change (r • A).charpolyRev = F A.charpolyRev
  rw [Matrix.charpolyRev, Matrix.charpolyRev, RingHom.map_det]
  congr 1
  ext i j : 1
  simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, map_sub, F,
    smul_eq_mul, map_mul]
  by_cases hij : i = j <;>
    simp [Matrix.one_apply, hij, Polynomial.coe_eval₂RingHom] <;> ring

theorem coeff_rev_smul (r : ℝ) (A : Matrix ι ι ℝ) (k : ℕ) :
    (r • A).charpolyRev.coeff k = A.charpolyRev.coeff k * r ^ k := by
  rw [charpolyRev_smul, Polynomial.comp_C_mul_X_coeff]

/-- A vanishing scalar normalization of a family with finite limits of all
reverse characteristic coefficients can converge only to a zero-spectrum matrix. -/
theorem zero_spectrum_normalized_limit {α : Type*} {l : Filter α} [l.NeBot]
    {s : α → ℝ} {M : α → Matrix ι ι ℝ} {W : Matrix ι ι ℝ}
    (hs : Tendsto s l (𝓝 0)) (hW : Tendsto (fun t => s t • M t) l (𝓝 W))
    {q : ℕ → ℝ} (hM : ∀ k, Tendsto (fun t => (M t).charpolyRev.coeff k) l (𝓝 (q k))) :
    W.charpoly = X ^ Fintype.card ι := by
  have hv : W.charpolyRev = 1 := by
    ext k
    by_cases hk : k = 0
    · subst k
      rw [Polynomial.coeff_zero_eq_eval_zero, Matrix.eval_charpolyRev, Polynomial.coeff_one_zero]
    · have hz : Tendsto (fun t => (s t • M t).charpolyRev.coeff k) l (𝓝 0) := by
        simpa only [coeff_rev_smul, zero_pow hk, mul_zero] using (hM k).mul (hs.pow k)
      rw [Polynomial.coeff_one, if_neg hk]
      exact tendsto_nhds_unique ((continuous_rev_coeff k).continuousAt.tendsto.comp hW) hz
  ext k
  by_cases hk : k ≤ Fintype.card ι
  · have hh := congrArg (fun p : ℝ[X] => p.coeff (Fintype.card ι - k)) hv
    change W.charpolyRev.coeff (Fintype.card ι - k) = (1 : ℝ[X]).coeff _ at hh
    rw [← W.reverse_charpoly, Polynomial.coeff_reverse, Matrix.charpoly_natDegree_eq_dim,
      Polynomial.revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hk] at hh
    rw [hh, Polynomial.coeff_one, Polynomial.coeff_X_pow]
    by_cases h : k = Fintype.card ι
    · simp [h]
    · have ht := lt_of_le_of_ne hk h
      have h' := Nat.ne_of_gt (Nat.sub_pos_of_lt ht)
      simp [h, h']
  · have hn := Nat.lt_of_not_ge hk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      ((Matrix.charpoly_natDegree_eq_dim W).symm ▸ hn), Polynomial.coeff_X_pow]
    simp [Nat.ne_of_gt hn]

private theorem tendsto_weighted_matrix {α : Type*} {l : Filter α}
    {d : α → ι → ℝ} {d₀ : ι → ℝ} {A : α → Matrix ι ι ℝ} {A₀ : Matrix ι ι ℝ}
    (hD : Tendsto d l (𝓝 d₀)) (hA : Tendsto A l (𝓝 A₀)) :
    Tendsto (fun n => diagonal (d n) * A n) l (𝓝 (diagonal d₀ * A₀)) := by
  have H : Continuous (fun p : (ι → ℝ) × Matrix ι ι ℝ => diagonal p.1 * p.2) :=
    continuous_fst.matrix_diagonal.matrix_mul continuous_snd
  exact H.continuousAt.tendsto.comp (hD.prodMk_nhds hA)

set_option maxHeartbeats 650000 in
/-- Uniform boundedness along any convergent matrix sequence when all
nonempty limit minors are nonzero and the scaled pencils' coefficients
have finite limits. The clipping sequence and subsequence are constructed,
not given as hypotheses. -/
theorem bounded_row_weights_of_rev_limits
    {A : ℕ → Matrix ι ι ℝ} {A₀ : Matrix ι ι ℝ}
    (hA : Tendsto A atTop (𝓝 A₀))
    (hminors : ∀ s : Set ι, s.Nonempty → principalMinor A₀ s ≠ 0)
    {d : ℕ → ι → ℝ} (hd : ∀ n i, 0 ≤ d n i)
    {q : ℕ → ℝ}
    (hcoeff : ∀ k, Tendsto (fun n => (diagonal (d n) * A n).charpolyRev.coeff k)
      atTop (𝓝 (q k))) :
    ∃ B : ℝ, ∀ᶠ n in atTop, ‖d n‖ ≤ B := by
  classical
  by_contra h
  have hp (k : ℕ) : ∃ j, k ≤ j ∧ (k : ℝ) + 1 < ‖d j‖ := by
    by_contra! hh
    exact h ⟨(k : ℝ) + 1, eventually_atTop.mpr ⟨k, hh⟩⟩
  choose j hj hj' using hp
  have hjlim : Tendsto j atTop atTop :=
    tendsto_atTop_mono hj tendsto_id
  let r (k : ℕ) := ‖d (j k)‖⁻¹
  let d' (k : ℕ) := r k • d (j k)
  have hdiv (k : ℕ) : 0 < ‖d (j k)‖ :=
    lt_trans (by positivity) (hj' k)
  have hd'n (k : ℕ) : ‖d' k‖ = 1 := by
    rw [show d' k = r k • d (j k) from rfl, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (hdiv k).le)]
    exact inv_mul_cancel₀ (hdiv k).ne'
  have hr : Tendsto r atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
      (fun k => (le_add_of_nonneg_right (show (0 : ℝ) ≤ 1 by norm_num)).trans (hj' k).le)
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  obtain ⟨w,_,φ,hφ,hlim⟩ := (isCompact_closedBall (0 : ι → ℝ) 1).tendsto_subseq
    (x := d') (fun k => by simpa [Metric.mem_closedBall, dist_eq_norm] using (hd'n k).le)
  have hwn : ‖w‖ = 1 := tendsto_nhds_unique
    (continuous_norm.continuousAt.tendsto.comp hlim)
    (tendsto_const_nhds.congr (fun k => (hd'n (φ k)).symm))
  have hwnz : ∃ i, w i ≠ 0 := by
    by_contra! hh
    have h0 : w = 0 := funext hh
    simp [h0] at hwn
  have hw₀ (i : ι) : 0 ≤ w i :=
    ge_of_tendsto ((continuous_apply i).continuousAt.tendsto.comp hlim)
      (Eventually.of_forall fun k => mul_nonneg (inv_nonneg.mpr (hdiv (φ k)).le)
        (hd _ _))
  have hidx : Tendsto (j ∘ φ) atTop atTop := hjlim.comp hφ.tendsto_atTop
  have hb : Tendsto (fun n => diagonal (d' (φ n)) * A (j (φ n))) atTop
      (𝓝 (diagonal w * A₀)) := by
    have hA' : Tendsto (fun n => A (j (φ n))) atTop (𝓝 A₀) := hA.comp hidx
    exact tendsto_weighted_matrix (d := fun n => d' (φ n)) hlim hA'
  have hb' : Tendsto (fun n => r (φ n) • (diagonal (d (j (φ n))) * A (j (φ n)))) atTop
      (𝓝 (diagonal w * A₀)) := by
    refine hb.congr fun n => ?_
    change diagonal (r (φ n) • d (j (φ n))) * A (j (φ n)) = _
    rw [Matrix.diagonal_smul, Matrix.smul_mul]
  apply not_zero_spectrum_of_nonnegative A₀ w hw₀ hwnz hminors
  exact zero_spectrum_normalized_limit (hr.comp hφ.tendsto_atTop) hb'
    (fun k => (hcoeff k).comp hidx)

/-- A convergent nonnegative diagonal sequence with nonzero limiting
determinant cannot lose any coordinate at the boundary. -/
theorem positive_limit_of_det_limit
    {α : Type*} {l : Filter α} [l.NeBot]
    {A : α → Matrix ι ι ℝ} {A₀ : Matrix ι ι ℝ} (hA : Tendsto A l (𝓝 A₀))
    {d : α → ι → ℝ} {d₀ : ι → ℝ} (hd : ∀ᶠ n in l, ∀ i, 0 ≤ d n i)
    (hD : Tendsto d l (𝓝 d₀))
    {a : ℝ} (ha : a ≠ 0)
    (hdet : Tendsto (fun n => (diagonal (d n) * A n).det) l (𝓝 a)) :
    ∀ i, 0 < d₀ i := by
  have H : Continuous (fun p : (ι → ℝ) × Matrix ι ι ℝ => (diagonal p.1 * p.2).det) :=
    (continuous_fst.matrix_diagonal.matrix_mul continuous_snd).matrix_det
  have hh : (diagonal d₀ * A₀).det = a :=
    tendsto_nhds_unique (H.continuousAt.tendsto.comp (hD.prodMk_nhds hA)) hdet
  intro i
  have h0 : 0 ≤ d₀ i :=
    ge_of_tendsto ((continuous_apply i).continuousAt.tendsto.comp hD)
      (hd.mono fun n hn => hn i)
  refine lt_of_le_of_ne h0 (fun he => ha ?_)
  rw [← hh, Matrix.det_mul, Matrix.det_diagonal,
    Finset.prod_eq_zero (Finset.mem_univ i) he.symm, zero_mul]

#print axioms IE28.positive_limit_of_det_limit
#print axioms IE28.zero_spectrum_normalized_limit
#print axioms IE28.bounded_row_weights_of_rev_limits

end
end IE28
