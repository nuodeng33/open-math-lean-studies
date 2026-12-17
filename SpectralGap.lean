module

public import CharacteristicGap
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

open Matrix Polynomial Filter Topology
open scoped BigOperators NNReal

namespace IE28
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Full complex root multiset, including algebraic multiplicities. Its
ordering is not chosen continuously and is irrelevant to the statements. -/
def rootVector (M : Matrix ι ι ℂ) : Fin (Fintype.card ι) → ℂ :=
  fun i => M.charpoly.roots.toList[i.val]'(by
    rw [Multiset.length_toList,
      Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits M.charpoly),
      Matrix.charpoly_natDegree_eq_dim]
    exact i.isLt)

theorem rootVector_mem (M : Matrix ι ι ℂ) (i : Fin (Fintype.card ι)) :
    rootVector M i ∈ M.charpoly.roots :=
  Multiset.mem_toList.mp (List.getElem_mem _)

private theorem rootsProduct (l : List ℂ) {m : ℕ} (hm : l.length = m) :
    (∏ i : Fin m, ((X : ℂ[X]) - C (l[i.val]'(hm.symm ▸ i.isLt)))) =
      (l.map (fun z => (X : ℂ[X]) - C z)).prod := by
  subst m
  exact Fin.prod_univ_fun_getElem l (fun z : ℂ => (X : ℂ[X]) - C z)

theorem charpoly_eq_rootVector (M : Matrix ι ι ℂ) :
    M.charpoly = ∏ i, ((X : ℂ[X]) - C (rootVector M i)) := by
  have hlen : M.charpoly.roots.toList.length = Fintype.card ι := by
    rw [Multiset.length_toList,
      Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits M.charpoly),
      Matrix.charpoly_natDegree_eq_dim]
  rw [show (∏ i, ((X : ℂ[X]) - C (rootVector M i))) =
      (M.charpoly.roots.toList.map (fun z => (X : ℂ[X]) - C z)).prod from rootsProduct _ hlen]
  have h := (IsAlgClosed.splits M.charpoly).eq_prod_roots_of_monic M.charpoly_monic
  refine h.trans ?_
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]

private theorem continuous_complex_prod_coeff {J Y : Type*} [TopologicalSpace Y]
    (s : Finset J) (p : J → Y → ℂ[X])
    (hp : ∀ i ∈ s, ∀ k, Continuous (fun y => (p i y).coeff k)) (k : ℕ) :
    Continuous (fun y => ((∏ i ∈ s, p i y)).coeff k) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simpa only [Finset.prod_empty] using
      (continuous_const : Continuous (fun _ : Y => (1 : ℂ[X]).coeff k))
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Polynomial.coeff_mul]
    apply continuous_finsetSum
    intro a _
    exact (hp i (Finset.mem_insert_self _ _) a.1).mul
      (ih (fun j hj => hp j (Finset.mem_insert_of_mem hj)) a.2)

theorem complex_coeff_limit_of_roots_one {M : ℕ → Matrix ι ι ℂ}
    (h : ∀ i, Tendsto (fun n => rootVector (M n) i) atTop (𝓝 1)) (k : ℕ) :
    Tendsto (fun n => (M n).charpoly.coeff k)
      atTop (𝓝 ((1 : Matrix ι ι ℂ).charpoly.coeff k)) := by
  have hc : Continuous (fun z : Fin (Fintype.card ι) → ℂ =>
      (∏ i, ((X : ℂ[X]) - C (z i))).coeff k) := by
    apply continuous_complex_prod_coeff
    intro i _ j
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C]
    apply continuous_const.sub
    by_cases hj : j = 0
    · simpa only [if_pos hj] using (continuous_apply i)
    · simpa only [if_neg hj] using (continuous_const :
        Continuous (fun _ : Fin (Fintype.card ι) → ℂ => (0 : ℂ)))
  have hr : Tendsto (fun n => rootVector (M n)) atTop
      (𝓝 (fun _ : Fin (Fintype.card ι) => (1 : ℂ))) :=
    tendsto_pi_nhds.mpr h
  have H := hc.continuousAt.tendsto.comp hr
  simp only [Function.comp_def, map_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at H
  simpa only [charpoly_eq_rootVector (M _), Matrix.charpoly_one] using H

theorem complexRootDomain : IsDomain ℂ := instIsDomain

/-- Genuine complex spectral radius, defined by the maximum modulus of the
characteristic roots (with the empty-dimensional maximum defined as zero). -/
def rootRadius (M : Matrix ι ι ℂ) : ℝ :=
  ((@Polynomial.roots ℂ _ complexRootDomain M.charpoly).toFinset.sup (fun z => ‖z‖₊) : ℝ≥0)

theorem rootRadius_nonneg (M : Matrix ι ι ℂ) : 0 ≤ rootRadius M :=
  NNReal.coe_nonneg _

theorem norm_le_rootRadius {M : Matrix ι ι ℂ} {z : ℂ} (hz : z ∈ M.charpoly.roots) :
    ‖z‖ ≤ rootRadius M :=
  NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun z : ℂ => ‖z‖₊)
    (Multiset.mem_toFinset.mpr hz))

/-- Direct bordered-free inverse eigenvalue identity at the physical
complex matrices. The inverse is the unit inverse, not an elementwise one. -/
theorem reciprocal_root (M : (Matrix ι ι ℂ)ˣ) {z : ℂ}
    (hz : z ∈ (M : Matrix ι ι ℂ).charpoly.roots) :
    z ≠ 0 ∧ 1 - z⁻¹ ∈ ((1 : Matrix ι ι ℂ) - (↑(M⁻¹) : Matrix ι ι ℂ)).charpoly.roots := by
  let A : Matrix ι ι ℂ := ↑M
  let B : Matrix ι ι ℂ := ↑(M⁻¹)
  have hD : IsUnit A.det := Matrix.isUnits_det_units M
  have hx : (scalar ι z - A).det = 0 := by
    rw [← Matrix.eval_charpoly]
    exact (Polynomial.mem_roots A.charpoly_monic.ne_zero).mp hz
  have hn : z ≠ 0 := by
    intro h
    subst z
    rw [map_zero, zero_sub, Matrix.det_neg] at hx
    exact (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hD.ne_zero) hx
  refine ⟨hn,(Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr ?_⟩
  change ((1 - B).charpoly).eval (1 - z⁻¹) = 0
  rw [Matrix.eval_charpoly]
  have hA : A * B = 1 := M.mul_inv
  have hs : (scalar ι z) * B = z • B := by
    rw [Matrix.scalar_apply, Matrix.smul_eq_diagonal_mul]
  have he : scalar ι (1 - z⁻¹) - (1 - B) = z⁻¹ • ((scalar ι z - A) * B) := by
    rw [sub_mul, hA, hs, smul_sub, smul_smul, inv_mul_cancel₀ hn, one_smul, map_sub, map_one]
    have hs' : scalar ι (z⁻¹) = z⁻¹ • (1 : Matrix ι ι ℂ) := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.scalar_apply,hij]
    rw [hs']
    abel
  rw [he, Matrix.det_smul, Matrix.det_mul, hx, zero_mul, mul_zero]

theorem root_close_of_inverse_radius (M : (Matrix ι ι ℂ)ˣ) {z : ℂ}
    (hz : z ∈ (M : Matrix ι ι ℂ).charpoly.roots)
    (hρ : rootRadius ((1 : Matrix ι ι ℂ) - (↑(M⁻¹) : Matrix ι ι ℂ)) < 1/2) :
    ‖z-1‖ ≤ 2 * rootRadius ((1 : Matrix ι ι ℂ) - (↑(M⁻¹) : Matrix ι ι ℂ)) := by
  obtain ⟨hn,h⟩ := reciprocal_root M hz
  have ht := norm_le_rootRadius h
  have hh : (1 : ℝ) ≤ ‖1-z⁻¹‖ + ‖z⁻¹‖ := by
    simpa only [sub_add_cancel, norm_one] using norm_add_le (1-z⁻¹) z⁻¹
  have he : (1:ℝ)/2 ≤ ‖z⁻¹‖ := by linarith only [hρ,ht,hh]
  have hb : ‖z‖ ≤ 2 := by
    rw [norm_inv] at he
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hn
    rw [inv_eq_one_div, le_div_iff₀ hpos] at he
    linarith only [he]
  have hs : z - 1 = z * (1 - z⁻¹) := by rw [mul_sub,mul_one,mul_inv_cancel₀ hn]
  rw [hs,norm_mul]
  exact mul_le_mul hb ht (norm_nonneg _) (by norm_num)

theorem coeff_limit_of_stiff_radius {M : ℕ → (Matrix ι ι ℂ)ˣ}
    (h : Tendsto (fun n => rootRadius ((1 : Matrix ι ι ℂ) -
        (↑((M n)⁻¹) : Matrix ι ι ℂ))) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun n => (↑(M n) : Matrix ι ι ℂ).charpoly.coeff k)
      atTop (𝓝 ((1 : Matrix ι ι ℂ).charpoly.coeff k)) := by
  apply complex_coeff_limit_of_roots_one
  intro i
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hu : Tendsto (fun n => 2 * rootRadius ((1 : Matrix ι ι ℂ) -
      (↑((M n)⁻¹) : Matrix ι ι ℂ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using h.const_mul 2
  refine squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) ?_ hu
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hn
  rw [dist_eq_norm]
  exact root_close_of_inverse_radius (M n) (rootVector_mem _ i) hn

/-- Transfer a genuine complex inverse-pencil radius limit back to the real
characteristic coefficients used by the compactness argument. -/
theorem real_rev_coeff_limit_of_stiff_radius {A : ℕ → Matrix ι ι ℝ}
    {U : ℕ → (Matrix ι ι ℂ)ˣ} (hU : ∀ n, (↑(U n) : Matrix ι ι ℂ) = (A n).map Complex.ofRealHom)
    (h : Tendsto (fun n => rootRadius ((1 : Matrix ι ι ℂ) -
        (↑((U n)⁻¹) : Matrix ι ι ℂ))) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun n => (A n).charpolyRev.coeff k)
      atTop (𝓝 ((1 : Matrix ι ι ℝ).charpolyRev.coeff k)) := by
  have H (j : ℕ) : Tendsto (fun n => (A n).charpoly.coeff j)
      atTop (𝓝 ((1 : Matrix ι ι ℝ).charpoly.coeff j)) := by
    have hj := Complex.continuous_re.continuousAt.tendsto.comp (coeff_limit_of_stiff_radius h j)
    have h1 : ((1 : Matrix ι ι ℝ).map Complex.ofRealHom) = (1 : Matrix ι ι ℂ) := Matrix.map_one _ (map_zero _) (map_one _)
    simpa only [Function.comp_def, hU, ← h1, Matrix.charpoly_map, Polynomial.coeff_map,
      Complex.ofRealHom_eq_coe, Complex.ofReal_re] using hj
  by_cases hk : k ≤ Fintype.card ι
  · simpa only [← Matrix.reverse_charpoly, Polynomial.coeff_reverse,
      Matrix.charpoly_natDegree_eq_dim, Polynomial.revAt_le hk] using H (Fintype.card ι-k)
  · have K (W : Matrix ι ι ℝ) : W.charpolyRev.coeff k = 0 := by
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [← Matrix.reverse_charpoly]
      exact (Polynomial.reverse_natDegree_le W.charpoly).trans_lt
        ((Matrix.charpoly_natDegree_eq_dim W).symm ▸ Nat.lt_of_not_ge hk)
    simpa only [K] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

/-- Section 5's **actual complex spectral radius** shell, in matrix
coordinates. Unit witnesses ensure every inverse is genuine. -/
theorem local_uniform_stiff_radius_units (A₀ : Matrix ι ι ℝ)
    (hm : ∀ s : Set ι, s.Nonempty → principalMinor A₀ s ≠ 0)
    (hno : ∀ d : ι → ℝ, (∀ i, 0 < d i) → ¬ RepeatedOne (diagonal d * A₀)) :
    ∃ ε > 0, ∀ A : Matrix ι ι ℝ, (∀ i j, |A i j - A₀ i j| < ε) →
      ∀ d : ι → ℝ, (∀ i, 0 < d i) →
      ∀ U : (Matrix ι ι ℂ)ˣ, (↑U : Matrix ι ι ℂ) = (diagonal d * A).map Complex.ofRealHom →
        ε ≤ rootRadius ((1 : Matrix ι ι ℂ) - (↑(U⁻¹) : Matrix ι ι ℂ)) := by
  classical
  by_contra! h
  let e (n : ℕ) : ℝ := 1 / ((n:ℝ) + 1)
  have ep (n : ℕ) : 0 < e n := by unfold e; positivity
  have et : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose A hA d hd U hU hr using fun n => h (e n) (ep n)
  have hA' : Tendsto A atTop (𝓝 A₀) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun n => by
        rw [Real.dist_eq]; exact (hA n i j).le) et)
  have hr' : Tendsto (fun n => rootRadius ((1 : Matrix ι ι ℂ) -
      (↑((U n)⁻¹) : Matrix ι ι ℂ))) atTop (𝓝 0) :=
    squeeze_zero (fun _ => rootRadius_nonneg _) (fun n => (hr n).le) et
  exact no_approach_repeated_one hA' hm hno (fun n i => (hd n i).le)
    (real_rev_coeff_limit_of_stiff_radius hU hr')

private theorem near_nonsingular (A₀ : Matrix ι ι ℝ) (h₀ : A₀.det ≠ 0) :
    ∃ ε > 0, ∀ A : Matrix ι ι ℝ, (∀ i j, |A i j - A₀ i j| < ε) → A.det ≠ 0 := by
  classical
  by_contra! h
  let e (n : ℕ) : ℝ := 1 / ((n:ℝ) + 1)
  have ep (n : ℕ) : 0 < e n := by unfold e; positivity
  have et : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose A hA hd using fun n => h (e n) (ep n)
  have hA' : Tendsto A atTop (𝓝 A₀) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun n => by
        rw [Real.dist_eq]; exact (hA n i j).le) et)
  have H : Continuous (fun A : Matrix ι ι ℝ => A.det) := continuous_id.matrix_det
  exact h₀ (tendsto_nhds_unique (H.continuousAt.tendsto.comp hA')
    (tendsto_const_nhds.congr (fun n => (hd n).symm)))

/-- The all-diagonal open uniform gap in actual complex inverse-matrix
spectral radius. Invertibility follows locally from the full minor; it is
not assumed for the nearby matrices or for the chosen diagonal weights. -/
theorem local_uniform_stiff_radius [Nonempty ι] (A₀ : Matrix ι ι ℝ)
    (hm : ∀ s : Set ι, s.Nonempty → principalMinor A₀ s ≠ 0)
    (hno : ∀ d : ι → ℝ, (∀ i, 0 < d i) → ¬ RepeatedOne (diagonal d * A₀)) :
    ∃ ε > 0, ∀ A : Matrix ι ι ℝ, (∀ i j, |A i j - A₀ i j| < ε) →
      ∀ d : ι → ℝ, (∀ i, 0 < d i) →
        ε ≤ rootRadius ((1 : Matrix ι ι ℂ) - ((diagonal d * A).map Complex.ofRealHom)⁻¹) := by
  classical
  have hd₀ : A₀.det ≠ 0 := by
    have H (s : Set ι) (hs : s = Set.univ) : principalMinor A₀ s = A₀.det := by
      let e : s ≃ ι :=
        ⟨Subtype.val, fun i => ⟨i, by rw [hs]; exact Set.mem_univ i⟩,
          fun _ => Subtype.ext rfl, fun _ => rfl⟩
      unfold principalMinor
      exact Matrix.det_submatrix_equiv_self e A₀
    exact H Set.univ rfl ▸ hm Set.univ Set.univ_nonempty
  obtain ⟨δ,hδ,hnear⟩ := near_nonsingular A₀ hd₀
  obtain ⟨e,he,hgap⟩ := local_uniform_stiff_radius_units A₀ hm hno
  refine ⟨min δ e, lt_min hδ he, ?_⟩
  intro A hA d hd
  have hA' : A.det ≠ 0 := hnear A (fun i j => (hA i j).trans_le (min_le_left _ _))
  let B : Matrix ι ι ℂ := (diagonal d * A).map Complex.ofRealHom
  have hB : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr (by
    change ((diagonal d * A).map Complex.ofRealHom).det ≠ 0
    have H := Complex.ofRealHom.map_det (diagonal d * A)
    change Complex.ofRealHom (diagonal d * A).det =
      ((diagonal d * A).map Complex.ofRealHom).det at H
    rw [← H, Matrix.det_mul, Matrix.det_diagonal, map_mul]
    apply mul_ne_zero
    · simpa only [Complex.ofRealHom_eq_coe, Complex.ofReal_ne_zero] using
        (Finset.prod_ne_zero_iff.mpr fun i _ => (hd i).ne')
    · simpa only [Complex.ofRealHom_eq_coe, Complex.ofReal_ne_zero] using hA'))
  have hb := hgap A (fun i j => (hA i j).trans_le (min_le_right _ _)) d hd hB.unit hB.unit_spec
  rw [Matrix.coe_units_inv, hB.unit_spec] at hb
  exact (min_le_right δ e).trans hb

#print axioms IE28.reciprocal_root
#print axioms IE28.real_rev_coeff_limit_of_stiff_radius
#print axioms IE28.local_uniform_stiff_radius_units
#print axioms IE28.local_uniform_stiff_radius

end
end IE28
