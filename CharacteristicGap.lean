module

public import LimitCompactness
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! A fixed full-minor obstruction gives a quantitative open obstruction in
characteristic data; no bound on the diagonal scalings is assumed. -/
open Matrix Polynomial Filter Topology

namespace IE28
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def RepeatedOne (A : Matrix ι ι ℝ) : Prop :=
  A.charpoly = (1 : Matrix ι ι ℝ).charpoly

theorem charpoly_eq_of_rev_eq {A B : Matrix ι ι ℝ}
    (h : A.charpolyRev = B.charpolyRev) : A.charpoly = B.charpoly := by
  ext k
  by_cases hk : k ≤ Fintype.card ι
  · have hh := congrArg (fun p : ℝ[X] => p.coeff (Fintype.card ι - k)) h
    change A.charpolyRev.coeff (Fintype.card ι - k) = B.charpolyRev.coeff _ at hh
    rw [← A.reverse_charpoly, ← B.reverse_charpoly, Polynomial.coeff_reverse,
      Polynomial.coeff_reverse, Matrix.charpoly_natDegree_eq_dim,
      Matrix.charpoly_natDegree_eq_dim, Polynomial.revAt_le (Nat.sub_le _ _),
      Nat.sub_sub_self hk] at hh
    exact hh
  · have hk' := Nat.lt_of_not_ge hk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((Matrix.charpoly_natDegree_eq_dim A).symm ▸ hk'),
        Polynomial.coeff_eq_zero_of_natDegree_lt ((Matrix.charpoly_natDegree_eq_dim B).symm ▸ hk')]

theorem repeated_one_of_rev_limits {A : ℕ → Matrix ι ι ℝ} {A₀ : Matrix ι ι ℝ}
    (hA : Tendsto A atTop (𝓝 A₀))
    (hminors : ∀ s : Set ι, s.Nonempty → principalMinor A₀ s ≠ 0)
    {d : ℕ → ι → ℝ} (hd : ∀ n i, 0 ≤ d n i)
    (ht : ∀ k : ℕ, Tendsto (fun n => (diagonal (d n) * A n).charpolyRev.coeff k)
      atTop (𝓝 ((1 : Matrix ι ι ℝ).charpolyRev.coeff k))) :
    ∃ d₀ : ι → ℝ, (∀ i, 0 < d₀ i) ∧ RepeatedOne (diagonal d₀ * A₀) := by
  obtain ⟨B,hB⟩ := bounded_row_weights_of_rev_limits hA hminors hd ht
  obtain ⟨d₀,_,φ,hφ,hD⟩ := (isCompact_closedBall (0 : ι → ℝ) B).tendsto_subseq'
    (x := d) (hB.mono (fun n hn => by simpa [Metric.mem_closedBall,dist_eq_norm] using hn)).frequently
  have hp : Tendsto (fun n => diagonal (d (φ n)) * A (φ n)) atTop
      (𝓝 (diagonal d₀ * A₀)) := by
    have H : Continuous (fun p : (ι → ℝ) × Matrix ι ι ℝ => diagonal p.1 * p.2) :=
      continuous_fst.matrix_diagonal.matrix_mul continuous_snd
    exact H.continuousAt.tendsto.comp (hD.prodMk_nhds (hA.comp hφ.tendsto_atTop))
  have hr : RepeatedOne (diagonal d₀ * A₀) := by
    apply charpoly_eq_of_rev_eq
    ext k
    exact tendsto_nhds_unique
      ((continuous_rev_coeff k).continuousAt.tendsto.comp hp) ((ht k).comp hφ.tendsto_atTop)
  have h1 : (diagonal d₀ * A₀).det = 1 := by
    change (diagonal d₀ * A₀).charpoly = (1 : Matrix ι ι ℝ).charpoly at hr
    rw [Matrix.det_eq_sign_charpoly_coeff,hr,← Matrix.det_eq_sign_charpoly_coeff,Matrix.det_one]
  have hn (i : ι) : 0 ≤ d₀ i :=
    ge_of_tendsto ((continuous_apply i).continuousAt.tendsto.comp hD)
      (Eventually.of_forall (fun n => hd (φ n) i))
  refine ⟨d₀,fun i => lt_of_le_of_ne (hn i) ?_,hr⟩
  intro hi
  rw [Matrix.det_mul,Matrix.det_diagonal,Finset.prod_eq_zero (Finset.mem_univ i) hi.symm,
    zero_mul] at h1
  exact zero_ne_one h1

theorem no_approach_repeated_one {A : ℕ → Matrix ι ι ℝ} {A₀ : Matrix ι ι ℝ}
    (hA : Tendsto A atTop (𝓝 A₀))
    (hm : ∀ s : Set ι, s.Nonempty → principalMinor A₀ s ≠ 0)
    (hno : ∀ d : ι → ℝ, (∀ i, 0 < d i) → ¬ RepeatedOne (diagonal d * A₀))
    {d : ℕ → ι → ℝ} (hd : ∀ n i, 0 ≤ d n i) :
    ¬ (∀ k : ℕ, Tendsto (fun n => (diagonal (d n) * A n).charpolyRev.coeff k)
      atTop (𝓝 ((1 : Matrix ι ι ℝ).charpolyRev.coeff k))) := by
  intro H
  obtain ⟨d₀,hpos,he⟩ := repeated_one_of_rev_limits hA hm hd H
  exact hno d₀ hpos he

theorem local_uniform_coefficient_gap (A₀ : Matrix ι ι ℝ)
    (hm : ∀ s : Set ι, s.Nonempty → principalMinor A₀ s ≠ 0)
    (hno : ∀ d : ι → ℝ, (∀ i, 0 < d i) → ¬ RepeatedOne (diagonal d * A₀)) :
    ∃ ε > 0, ∀ A : Matrix ι ι ℝ, (∀ i j, |A i j - A₀ i j| < ε) →
      ∀ d : ι → ℝ, (∀ i, 0 < d i) →
        ∃ k : ℕ, ε ≤ |(diagonal d * A).charpolyRev.coeff k -
          (1 : Matrix ι ι ℝ).charpolyRev.coeff k| := by
  classical
  by_contra! h
  let e (n : ℕ) : ℝ := 1 / ((n:ℝ) + 1)
  have ep (n : ℕ) : 0 < e n := by unfold e; positivity
  have et : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose A hA d hd he using fun n => h (e n) (ep n)
  have hA' : Tendsto A atTop (𝓝 A₀) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun n => by
        rw [Real.dist_eq]; exact (hA n i j).le) et)
  apply no_approach_repeated_one hA' hm hno (fun n i => (hd n i).le)
  intro k
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => by
    rw [Real.dist_eq]
    exact (he n k).le) et

#print axioms IE28.repeated_one_of_rev_limits
#print axioms IE28.no_approach_repeated_one
#print axioms IE28.local_uniform_coefficient_gap

end
end IE28
