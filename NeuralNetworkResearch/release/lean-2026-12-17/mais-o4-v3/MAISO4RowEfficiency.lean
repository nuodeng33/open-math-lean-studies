import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Row efficiencies for O4

A matrix supported on a projected subspace has total diagonal row efficiency
bounded by the projection trace. This estimate uses only finite
Cauchy–Schwarz and the symmetric idempotent matrix identities.
-/

open scoped BigOperators

namespace MAIS.O4RowEfficiency

/-- The between-component variance of two endpoint atoms and one midpoint
component, with endpoint weights at least k times the component weight. -/
theorem endpoint_pair_mixture_lower {a b k : ℝ} (hk : 0 ≤ k)
    (ha : k ≤ a) (hb : k ≤ b) :
    k / 2 ≤ (a * b + (a + b) / 4) / (a + b + 1) := by
  have hden : 0 < a + b + 1 := by linarith
  have hprod : 0 ≤ (a - k) * (b - k) :=
    mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
  have hsum : 0 ≤ (2 * k + 1) * ((a - k) + (b - k)) :=
    mul_nonneg (by linarith) (by linarith)
  apply (le_div_iff₀ hden).mpr
  nlinarith only [hprod, hsum]

/-- Moment inequality in the gain derivative for a nonpositive row offset. -/
theorem nonpositive_offset_gain_derivative_nonneg {m₁ m₂ m₃ : ℝ}
    (hsecond : 0 ≤ m₂) (hordered : m₃ ≤ m₂) (hcs : m₂ ^ 2 ≤ m₁ * m₃) :
    0 ≤ 4 * m₁ * m₃ - 3 * m₂ ^ 2 - m₂ * m₃ := by
  nlinarith only [hcs, mul_nonneg hsecond (sub_nonneg.mpr hordered)]

/-- Beyond the upper endpoint of the uniform own input, the polynomial
continuations bound the true zero square and cross moments from opposite sides. -/
theorem inactive_own_input_moment_extensions {d : ℝ} (hd : d ≤ -1) :
    (1 + d) ^ 3 / 3 ≤ 0 ∧ 0 ≤ 1 / 3 + d / 2 - d ^ 3 / 6 := by
  constructor
  · have hprod : (1 + d) ^ 2 * (1 + d) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
    nlinarith only [hprod]
  · have hprod : 0 ≤ (1 + d) ^ 2 * (2 - d) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    nlinarith only [hprod]

/-- The two moment bounds transfer a polynomial lower bound to the true row gain margin. -/
theorem gain_margin_ge_of_moment_bounds {T Hpoly H C Cpoly : ℝ}
    (hT : 0 ≤ T) (hH : Hpoly ≤ H) (hC : 0 ≤ C) (hCpoly : C ≤ Cpoly) :
    T * Hpoly - Cpoly ^ 2 ≤ T * H - C ^ 2 := by
  have hsq : 0 ≤ (Cpoly - C) * (Cpoly + C) :=
    mul_nonneg (sub_nonneg.mpr hCpoly) (by linarith)
  nlinarith only [hsq, mul_le_mul_of_nonneg_left hH hT]

/-- The reciprocal pair potential is maximized by equal denominators at fixed sum. -/
theorem reciprocal_midpoint_le_average {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    4 / (a + b) ≤ 1 / a + 1 / b := by
  rw [div_add_div _ _ ha.ne' hb.ne']
  apply (div_le_div_iff₀ (add_pos ha hb) (mul_pos ha hb)).mpr
  nlinarith only [sq_nonneg (a - b)]

/-- Comparing independent row scales with one tied scale adds a weighted variance. -/
theorem weighted_scale_completion {ι : Type*} [Fintype ι] (w r : ι → ℝ) (t μ : ℝ)
    (hmean : (∑ i, w i * (r i - μ)) = 0) :
    (∑ i, w i * (t - r i) ^ 2) =
      (∑ i, w i) * (t - μ) ^ 2 + ∑ i, w i * (r i - μ) ^ 2 := by
  calc
    (∑ i, w i * (t - r i) ^ 2) =
        ∑ i, (w i * (t - μ) ^ 2 - 2 * (t - μ) * (w i * (r i - μ))
          + w i * (r i - μ) ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, hmean, mul_zero, sub_zero]

noncomputable section

variable {ι : Type*} [Fintype ι]

def rowNormSq (G : Matrix ι ι ℝ) (i : ι) : ℝ :=
  ∑ j, G i j ^ 2

/-- The affine efficiency associated to a row's diagonal coefficient.
Lean's division convention assigns a zero row efficiency zero. -/
def rowEfficiency (G : Matrix ι ι ℝ) (i : ι) : ℝ :=
  G i i ^ 2 / rowNormSq G i

/-- For a one-axis Gram matrix, each row efficiency is its share of the
total squared column length. The formula includes zero columns. -/
theorem outer_rowEfficiency (x : ι → ℝ) (i : ι) :
    rowEfficiency (fun j k => x j * x k) i = x i ^ 2 / ∑ j, x j ^ 2 := by
  unfold rowEfficiency rowNormSq
  simp only [mul_pow, ← Finset.mul_sum]
  by_cases h : x i = 0
  · simp [h]
  · exact mul_div_mul_left _ _ (pow_ne_zero _ h)

/-- The gain tangents for a nonzero one-axis Gram use a total efficiency
of one, including after unequal rescaling of the columns. -/
theorem sum_outer_rowEfficiency (x : ι → ℝ) (h : (∑ j, x j ^ 2) ≠ 0) :
    (∑ i, rowEfficiency (fun j k => x j * x k) i) = 1 := by
  simp only [outer_rowEfficiency, ← Finset.sum_div, div_self h]

/-- A symmetric stress annihilated by a map with one-dimensional kernel
is its trace times the outer product of the unit kernel vector. -/
theorem corank_one_stress {κ : Type*} [Fintype κ]
    (W : Matrix κ ι ℝ) (M : Matrix ι ι ℝ) (z : ι → ℝ)
    (hsym : M.transpose = M) (hzero : W * M = 0)
    (hker : ∀ x : ι → ℝ, W.mulVec x = 0 → ∃ a : ℝ, ∀ i, x i = a * z i)
    (hunit : (∑ i, z i ^ 2) = 1) :
    ∀ i j, M i j = M.trace * z i * z j := by
  classical
  have hcol (j : ι) : W.mulVec (fun i => M i j) = 0 := by
    funext i
    simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Pi.zero_apply, Matrix.zero_apply]
      using congrArg (fun N : Matrix κ ι ℝ => N i j) hzero
  choose a ha using fun j => hker (fun i => M i j) (hcol j)
  have hnonzero : ∃ k, z k ≠ 0 := by
    by_contra! h
    simp [h] at hunit
  obtain ⟨k, hk⟩ := hnonzero
  have ha_eq (j : ι) : a j = (a k / z k) * z j := by
    have hij : M k j = M j k := congrArg (fun N : Matrix ι ι ℝ => N j k) hsym
    rw [div_mul_eq_mul_div]
    exact (eq_div_iff hk).mpr (by simpa only [ha] using hij)
  have htrace : M.trace = a k / z k := calc
    M.trace = ∑ i, (a k / z k) * z i ^ 2 := by
      unfold Matrix.trace
      apply Finset.sum_congr rfl
      intro i _
      change M i i = _
      rw [ha i i, ha_eq i]
      ring
    _ = a k / z k := by rw [← Finset.mul_sum, hunit, mul_one]
  intro i j
  rw [ha j i, ha_eq j, htrace]
  ring

private def weightedProjectorGap (x y z : ℝ) : ℝ :=
  4 * (x ^ 2 + y ^ 2 + z ^ 2) ^ 3 * ((y - z) ^ 2 + (z - x) ^ 2 + (x - y) ^ 2) -
    27 * (x ^ 2 * (y ^ 2 + z ^ 2) ^ 2 * (y - z) ^ 2 +
      y ^ 2 * (z ^ 2 + x ^ 2) ^ 2 * (z - x) ^ 2 + z ^ 2 * (x ^ 2 + y ^ 2) ^ 2 * (x - y) ^ 2)

private theorem weightedProjectorGap_ordered {x y z : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) : 0 ≤ weightedProjectorGap x y z := by
  let b := y - x
  let c := z - y
  have hb : 0 ≤ b := sub_nonneg.mpr hxy
  have hc : 0 ≤ c := sub_nonneg.mpr hyz
  have hpoly : weightedProjectorGap x y z =
      72 * x ^ 4 * (b ^ 2 + b * c + c ^ 2) ^ 2 +
      4 * x ^ 3 * (2 * b + c) * (b ^ 2 + b * c + c ^ 2) * (19 * b ^ 2 + 19 * b * c + 34 * c ^ 2) +
      3 * x ^ 2 * (46 * b ^ 6 + 138 * b ^ 5 * c + 301 * b ^ 4 * c ^ 2 +
        372 * b ^ 3 * c ^ 3 + 345 * b ^ 2 * c ^ 4 + 182 * b * c ^ 5 + 38 * c ^ 6) +
      6 * x * (2 * b + c) * (5 * b ^ 6 + 15 * b ^ 5 * c + 34 * b ^ 4 * c ^ 2 +
        43 * b ^ 3 * c ^ 3 + 50 * b ^ 2 * c ^ 4 + 31 * b * c ^ 5 + 8 * c ^ 6) +
      10 * b ^ 8 + 40 * b ^ 7 * c + 112 * b ^ 6 * c ^ 2 + 196 * b ^ 5 * c ^ 3 +
        283 * b ^ 4 * c ^ 4 + 286 * b ^ 3 * c ^ 5 + 173 * b ^ 2 * c ^ 6 + 56 * b * c ^ 7 + 8 * c ^ 8 := by
    dsimp [weightedProjectorGap, b, c]
    ring
  rw [hpoly]
  positivity

/-- At a normalized nonnegative projector null vector, weighting the
off-diagonal imbalance by the relative row efficiency gives the factor one third. -/
theorem projector_weighted_imbalance_le {x y z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    (3 / 2) ^ 2 * (x ^ 2 * (y ^ 2 + z ^ 2) ^ 2 * (y - z) ^ 2 +
      y ^ 2 * (z ^ 2 + x ^ 2) ^ 2 * (z - x) ^ 2 + z ^ 2 * (x ^ 2 + y ^ 2) ^ 2 * (x - y) ^ 2) ≤
        ((y - z) ^ 2 + (z - x) ^ 2 + (x - y) ^ 2) / 3 := by
  have h : 0 ≤ weightedProjectorGap x y z := by
    rcases le_total x y with hxy | hyx
    · rcases le_total y z with hyz | hzy
      · exact weightedProjectorGap_ordered hx hxy hyz
      · rcases le_total x z with hxz | hzx
        · convert weightedProjectorGap_ordered hx hxz hzy using 1
          unfold weightedProjectorGap
          ring
        · convert weightedProjectorGap_ordered hz hzx hxy using 1
          unfold weightedProjectorGap
          ring
    · rcases le_total x z with hxz | hzx
      · convert weightedProjectorGap_ordered hy hyx hxz using 1
        unfold weightedProjectorGap
        ring
      · rcases le_total y z with hyz | hzy
        · convert weightedProjectorGap_ordered hy hyz hzx using 1
          unfold weightedProjectorGap
          ring
        · convert weightedProjectorGap_ordered hz hzy hyx using 1
          unfold weightedProjectorGap
          ring
  unfold weightedProjectorGap at h
  rw [hn] at h
  norm_num at h ⊢
  linarith only [h]

set_option maxHeartbeats 3000000 in
/-- The sorted near-region projector inequality with an eighth-power correction. -/
theorem weighted_projector_near_bonus {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    let x := a + (3 / 2) * (b + c)
    let y := x + b
    let z := y + c
    let h := x ^ 2 + y ^ 2 + z ^ 2
    let M := (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2
    let E := (x * (h - x ^ 2) * (y - z)) ^ 2 +
      (y * (h - y ^ 2) * (z - x)) ^ 2 + (z * (h - z ^ 2) * (x - y)) ^ 2
    9 * h ^ 4 * E + (10 / 81) * ((h - 3 * x ^ 2) ^ 8 + (z ^ 2 - y ^ 2) ^ 8) ≤
      (4 / 3) * h ^ 7 * M := by
  dsimp
  apply sub_nonneg.mp
  ring_nf
  positivity

private theorem rowNormSq_nonneg (G : Matrix ι ι ℝ) (i : ι) : 0 ≤ rowNormSq G i :=
  Finset.sum_nonneg fun j _ => sq_nonneg (G i j)

theorem projection_diagonal_eq_rowNormSq {P : Matrix ι ι ℝ}
    (hP : P.transpose = P) (hPP : P * P = P) (i : ι) :
    P i i = rowNormSq P i := by
  have hdiag : (P * P) i i = P i i := by rw [hPP]
  rw [Matrix.mul_apply] at hdiag
  calc
    P i i = ∑ j, P i j * P j i := hdiag.symm
    _ = rowNormSq P i := by
      apply Finset.sum_congr rfl
      intro j _
      have h : P j i = P i j := congrArg (fun M : Matrix ι ι ℝ => M i j) hP
      rw [h, pow_two]

theorem diagonal_sq_le_rowNormSq_mul_projection_diagonal {G P : Matrix ι ι ℝ}
    (hP : P.transpose = P) (hPP : P * P = P) (hGP : G * P = G) (i : ι) :
    G i i ^ 2 ≤ rowNormSq G i * P i i := by
  have hdiag : (G * P) i i = G i i := by rw [hGP]
  rw [Matrix.mul_apply] at hdiag
  have hcol : (∑ j, P j i ^ 2) = rowNormSq P i := by
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (· ^ 2) (congrArg (fun M : Matrix ι ι ℝ => M i j) hP)
  calc
    G i i ^ 2 = (∑ j, G i j * P j i) ^ 2 := congrArg (· ^ 2) hdiag.symm
    _ ≤ rowNormSq G i * (∑ j, P j i ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => G i j) (fun j => P j i)
    _ = _ := by rw [hcol, ← projection_diagonal_eq_rowNormSq hP hPP i]

theorem rowEfficiency_le_projection_diagonal {G P : Matrix ι ι ℝ}
    (hP : P.transpose = P) (hPP : P * P = P) (hGP : G * P = G) (i : ι) :
    rowEfficiency G i ≤ P i i := by
  unfold rowEfficiency
  by_cases hzero : rowNormSq G i = 0
  · rw [hzero, div_zero, projection_diagonal_eq_rowNormSq hP hPP i]
    exact rowNormSq_nonneg P i
  · have hpos := lt_of_le_of_ne (rowNormSq_nonneg G i) (fun h => hzero h.symm)
    rw [div_le_iff₀ hpos, mul_comm]
    exact diagonal_sq_le_rowNormSq_mul_projection_diagonal hP hPP hGP i

theorem sum_rowEfficiency_le_trace {G P : Matrix ι ι ℝ}
    (hP : P.transpose = P) (hPP : P * P = P) (hGP : G * P = G) :
    (∑ i, rowEfficiency G i) ≤ P.trace :=
  Finset.sum_le_sum fun i _ => rowEfficiency_le_projection_diagonal hP hPP hGP i

/-- Project onto the range of the transpose to bound the sum of row efficiencies
by the matrix rank. -/
theorem sum_rowEfficiency_le_rank (G : Matrix ι ι ℝ) :
    (∑ i, rowEfficiency G i) ≤ (G.rank : ℝ) := by
  classical
  let b := EuclideanSpace.basisFun ι ℝ
  let Φ := LinearMap.toMatrixOrthonormal b
  let T := Matrix.toLin b.toBasis b.toBasis G.transpose
  let U := LinearMap.range T
  let p : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι := U.starProjection
  let P := Φ p
  have hProj : LinearMap.IsProj U p :=
    ⟨U.starProjection_apply_mem, fun _ hx => U.starProjection_eq_self_iff.mpr hx⟩
  have hsym : P.transpose = P := by
    ext i j
    change LinearMap.toMatrixOrthonormal b p j i = LinearMap.toMatrixOrthonormal b p i j
    rw [LinearMap.toMatrixOrthonormal_apply_apply, LinearMap.toMatrixOrthonormal_apply_apply]
    exact (real_inner_comm (p (b i)) (b j)).trans (U.starProjection_isSymmetric (b i) (b j))
  have hPP : P * P = P := by
    change Φ p * Φ p = Φ p
    rw [← map_mul, hProj.isIdempotentElem.eq]
  have hT : Φ T = G.transpose := LinearMap.toMatrix_toLin b.toBasis b.toBasis _
  have hfix : p * T = T := by
    apply LinearMap.ext
    intro x
    exact hProj.map_id _ (LinearMap.mem_range_self T x)
  have hPG : P * G.transpose = G.transpose := calc
    P * G.transpose = Φ p * Φ T := by rw [hT]
    _ = Φ (p * T) := (map_mul Φ p T).symm
    _ = _ := by rw [hfix, hT]
  have hGP : G * P = G := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, hsym]
      using congrArg Matrix.transpose hPG
  have hrank : G.rank = Module.finrank ℝ U := calc
    G.rank = G.transpose.rank := (Matrix.rank_transpose G).symm
    _ = _ := Matrix.rank_eq_finrank_range_toLin G.transpose b.toBasis b.toBasis
  calc
    (∑ i, rowEfficiency G i) ≤ P.trace := sum_rowEfficiency_le_trace hsym hPP hGP
    _ = LinearMap.trace ℝ (EuclideanSpace ℝ ι) p :=
      (LinearMap.trace_eq_matrix_trace ℝ b.toBasis p).symm
    _ = (Module.finrank ℝ U : ℝ) := hProj.trace
    _ = (G.rank : ℝ) := congrArg (fun k : ℕ => (k : ℝ)) hrank.symm

/-- Row-dependent budgets with nonpositive total preserve the strict gain bound. -/
theorem sum_gain_lt_of_row_budgets (G : Matrix ι ι ℝ) {r : ℕ} (hrank : G.rank ≤ r)
    (F budget : ι → ℝ) (base K : ℝ) (hK : 0 ≤ K)
    (hbudget : (∑ i, budget i) ≤ 0)
    (hrow : ∀ i, F i ≤ base + K * rowEfficiency G i + budget i)
    (hstrict : ∃ i, F i < base + K * rowEfficiency G i + budget i) :
    (∑ i, F i) < (Fintype.card ι : ℝ) * base + K * (r : ℝ) := by
  have hp : (∑ i, rowEfficiency G i) ≤ (r : ℝ) :=
    (sum_rowEfficiency_le_rank G).trans (by exact_mod_cast hrank)
  calc
    (∑ i, F i) < ∑ i, (base + K * rowEfficiency G i + budget i) := by
      obtain ⟨i, hi⟩ := hstrict
      exact Finset.sum_lt_sum (fun j _ => hrow j) ⟨i, Finset.mem_univ i, hi⟩
    _ = (Fintype.card ι : ℝ) * base + K * (∑ i, rowEfficiency G i) + ∑ i, budget i := by
      simp [Finset.sum_add_distrib, ← Finset.mul_sum, nsmul_eq_mul]
    _ ≤ (Fintype.card ι : ℝ) * base + K * (r : ℝ) := by
      linarith [mul_le_mul_of_nonneg_left hp hK]

/-- The unit-diagonal three-column determinant with a nonnegative edge
bounds the negative squared mass up to twice the positive squared mass. -/
theorem three_edge_determinant_budget {a b c : ℝ}
    (ha₀ : -1 ≤ a) (hb₀ : -1 ≤ b) (hc : 0 ≤ c)
    (hdet : 1 = a ^ 2 + b ^ 2 + c ^ 2 - 2 * a * b * c) :
    1 ≤ (min a 0) ^ 2 + (min b 0) ^ 2 + (min c 0) ^ 2 +
      2 * ((max a 0) ^ 2 + (max b 0) ^ 2 + (max c 0) ^ 2) := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · rw [min_eq_left ha, min_eq_left hb, min_eq_right hc,
      max_eq_right ha, max_eq_right hb, max_eq_left hc]
    nlinarith only [hdet, mul_nonneg (mul_nonneg_of_nonpos_of_nonpos ha hb) hc, sq_nonneg c]
  · rw [min_eq_left ha, min_eq_right hb, min_eq_right hc,
      max_eq_right ha, max_eq_left hb, max_eq_left hc]
    have h : 0 ≤ (1+a)*(b*c) := mul_nonneg (by linarith) (mul_nonneg hb hc)
    nlinarith only [hdet, h, sq_nonneg (b-c)]
  · rw [min_eq_right ha, min_eq_left hb, min_eq_right hc,
      max_eq_left ha, max_eq_right hb, max_eq_left hc]
    have h : 0 ≤ (1+b)*(a*c) := mul_nonneg (by linarith) (mul_nonneg ha hc)
    nlinarith only [hdet, h, sq_nonneg (a-c)]
  · rw [min_eq_right ha, min_eq_right hb, min_eq_right hc,
      max_eq_left ha, max_eq_left hb, max_eq_left hc]
    nlinarith only [hdet, mul_nonneg (mul_nonneg ha hb) hc, sq_nonneg a, sq_nonneg b, sq_nonneg c]

/-- When two edges are negative, their squared spectral radius is at most
one plus the remaining positive correlation. -/
theorem three_edge_negative_radius_sq_le {a b p : ℝ} (hp : 0 ≤ p) (hp' : p < 1)
    (hdet : 1 = a ^ 2 + b ^ 2 + p ^ 2 - 2 * a * b * p) :
    a ^ 2 + b ^ 2 ≤ 1 + p := by
  have hfactor : (1 - p) * (1 + p - (a ^ 2 + b ^ 2)) = p * (a - b) ^ 2 := by
    nlinarith only [hdet]
  by_contra! hlt
  have hneg : (1 - p) * (1 + p - (a ^ 2 + b ^ 2)) < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr hp') (sub_neg.mpr hlt)
  rw [hfactor] at hneg
  exact (not_lt_of_ge (mul_nonneg hp (sq_nonneg (a - b)))) hneg

/-- A nonzero first component satisfying a two-block quadratic bound forces
the product of the diagonal coefficients below the squared cross coefficient. -/
theorem two_block_quadratic_budget {a b x y c : ℝ} (hb : 0 ≤ b) (hx : 0 < x)
    (h : a * x ^ 2 + b * y ^ 2 ≤ 2 * c * x * y) : a * b ≤ c ^ 2 := by
  have hscaled := mul_le_mul_of_nonneg_left h hb
  have hproduct : 0 ≤ (c ^ 2 - a * b) * x ^ 2 := by
    nlinarith only [hscaled, sq_nonneg (c * x - b * y)]
  by_contra! hlt
  exact (not_lt_of_ge hproduct) (mul_neg_of_neg_of_pos (sub_neg.mpr hlt) (sq_pos_of_pos hx))

/-- At the finite dense cap, a legal direction near the minimum eigenline
forces the lower eigenvalue above the row-response floor. -/
theorem dense_frame_min_of_rayleigh {y τ s : ℝ} (hy : y ≤ τ)
    (hτ : τ ≤ 1139 / 1000) (hs : s ≤ 4 / 125)
    (hresponse : 1 ≤ y + 2 * (τ - y) * s) : 99 / 100 < y := by
  have hscaled := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * (τ - y) by linarith)
  nlinarith only [hτ, hresponse, hscaled]

/-- Retaining both eigenvalues in the scale bound also controls the upper
eigenvalue when the lower eigenvalue is slightly below one. -/
theorem dense_frame_max_of_scale {x y : ℝ} (hy : 99 / 100 ≤ y) (hxy : y ≤ x)
    (hscale : (x ^ 2 + y ^ 2) / (x + y) - 1 ≤ 43 / 500) : x < 117 / 100 := by
  have hsum : 0 < x + y := by linarith
  have henergy : x ^ 2 + y ^ 2 ≤ (1 + 43 / 500) * (x + y) :=
    (div_le_iff₀ hsum).mp (by linarith only [hscale])
  by_contra! hx
  nlinarith only [hy, hx, henergy, sq_nonneg (x - 117 / 100), sq_nonneg (y - 99 / 100)]

private def efficiencyCredit (p : ℝ) : ℝ := (max 0 (50 * p - 49)) ^ 2
private def efficiencyRamp (p : ℝ) : ℝ := min 1 (max 0 (11 / 2 - 10 * p))
private def efficiencyLowCharge (p : ℝ) : ℝ := min 1 ((max 0 (3 - 50 * p)) ^ 2)

private theorem efficiencyRamp_sum_ge {y z d : ℝ} (hd : 0 ≤ d) (hyz : y + z ≤ 1 + d) :
    1 - 10 * d ≤ efficiencyRamp y + efficiencyRamp z := by
  unfold efficiencyRamp
  by_cases hY : 1 ≤ max 0 (11 / 2 - 10 * y)
  · rw [min_eq_left hY]
    linarith [le_min (show (0 : ℝ) ≤ 1 by norm_num) (le_max_left 0 (11 / 2 - 10 * z))]
  by_cases hZ : 1 ≤ max 0 (11 / 2 - 10 * z)
  · rw [min_eq_left hZ]
    linarith [le_min (show (0 : ℝ) ≤ 1 by norm_num) (le_max_left 0 (11 / 2 - 10 * y))]
  rw [min_eq_right (le_of_not_ge hY), min_eq_right (le_of_not_ge hZ)]
  linarith [le_max_right 0 (11 / 2 - 10 * y), le_max_right 0 (11 / 2 - 10 * z)]

/-- Three ordered efficiencies obey the signed correction budget on the
three-feature plateau. -/
theorem balanced_efficiency_correction_le {x y z : ℝ}
    (hx : x ≤ 1) (hy : y ≤ x) (hz : z ≤ y) (hsum : x + y + z ≤ 2) :
    efficiencyCredit x + efficiencyCredit y + efficiencyCredit z ≤
      efficiencyRamp x + efficiencyRamp y + efficiencyRamp z +
        efficiencyLowCharge x + efficiencyLowCharge y + efficiencyLowCharge z := by
  have credit_zero (p : ℝ) (hp : p ≤ 49 / 50) : efficiencyCredit p = 0 := by
    simp [efficiencyCredit, max_eq_left (show 50 * p - 49 ≤ 0 by linarith)]
  have credit_one (p : ℝ) (hp : p ≤ 1) : efficiencyCredit p ≤ 1 := by
    unfold efficiencyCredit
    have h : max 0 (50 * p - 49) ≤ 1 := max_le (by norm_num) (by linarith)
    nlinarith [mul_nonneg (le_max_left 0 (50 * p - 49)) (sub_nonneg.mpr h)]
  have ramp_nonneg (p : ℝ) : 0 ≤ efficiencyRamp p :=
    le_min (by norm_num) (le_max_left _ _)
  have low_nonneg (p : ℝ) : 0 ≤ efficiencyLowCharge p :=
    le_min (by norm_num) (sq_nonneg _)
  by_cases hxs : x ≤ 49 / 50
  · rw [credit_zero x hxs, credit_zero y (hy.trans hxs), credit_zero z (hz.trans (hy.trans hxs))]
    linarith [ramp_nonneg x, ramp_nonneg y, ramp_nonneg z, low_nonneg x, low_nonneg y, low_nonneg z]
  by_cases hys : y ≤ 49 / 50
  · have hδ : 0 ≤ 1 - x := sub_nonneg.mpr hx
    have hcredit : efficiencyCredit x ≤ 1 - 10 * (1 - x) := by
      unfold efficiencyCredit
      rw [max_eq_right (show 0 ≤ 50 * x - 49 by linarith [lt_of_not_ge hxs])]
      nlinarith only [mul_nonneg hδ (show 0 ≤ 90 - 2500 * (1 - x) by linarith [lt_of_not_ge hxs])]
    have hramp := efficiencyRamp_sum_ge hδ (show y + z ≤ 1 + (1 - x) by linarith)
    rw [credit_zero y hys, credit_zero z (hz.trans hys)]
    linarith [ramp_nonneg x, low_nonneg x, low_nonneg y, low_nonneg z]
  · have hzsmall : z ≤ 1 / 25 := by linarith [lt_of_not_ge hxs, lt_of_not_ge hys]
    have hramp : efficiencyRamp z = 1 := by
      exact min_eq_left (le_trans (by linarith : 1 ≤ 11 / 2 - 10 * z) (le_max_right _ _))
    have hlow : efficiencyLowCharge z = 1 := by
      apply min_eq_left
      have hmax : 1 ≤ max 0 (3 - 50 * z) := le_trans (by linarith) (le_max_right _ _)
      nlinarith [sq_nonneg (max 0 (3 - 50 * z) - 1)]
    rw [credit_zero z (by linarith), hramp, hlow]
    linarith [credit_one x hx, credit_one y (hy.trans hx), ramp_nonneg x, ramp_nonneg y,
      low_nonneg x, low_nonneg y]

/-- The pair-risk derivative is increasing between the smaller and larger
normalized coefficients when both are at most one and their product is at most two thirds. -/
theorem pair_risk_derivative_le {r s : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r)
    (hr : r ≤ 1) (hprod : r * s ≤ 2 / 3) :
    s ^ 2 * (4 - 3 * s) ≤ r ^ 2 * (4 - 3 * r) := by
  have hsum : r + s ≤ 1 + r * s := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ 1 - s by linarith)]
  have hrs : 0 ≤ r * s := mul_nonneg (hs.trans hsr) hs
  have hfactor : 0 ≤ 4 * (r + s) - 3 * (r + s) ^ 2 + 3 * (r * s) := by
    by_cases h : r + s ≤ 4 / 3
    · nlinarith only [hrs, mul_nonneg (show 0 ≤ r + s by linarith) (show 0 ≤ 4 - 3 * (r + s) by linarith)]
    · have hcompare := mul_nonneg (sub_nonneg.mpr hsum)
        (show 0 ≤ 3 * (r + s + 1 + r * s) - 4 by linarith [lt_of_not_ge h])
      have hbudget := mul_nonneg hrs (show 0 ≤ 2 - 3 * (r * s) by linarith)
      nlinarith only [hcompare, hbudget, hprod]
  have h := mul_nonneg (sub_nonneg.mpr hsr) hfactor
  nlinarith only [h]

/-- A positive eigenvector of a symmetric matrix with nonpositive off-diagonal
entries has the lowest Rayleigh quotient. -/
theorem rayleigh_ge_of_positive_eigenvector (A : Matrix ι ι ℝ) (z x : ι → ℝ)
    (eigenvalue : ℝ) (hz : ∀ i, 0 < z i) (hA : ∀ i j, A i j = A j i)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hvec : ∀ i, ∑ j, A i j * z j = eigenvalue * z i) :
    eigenvalue * (∑ i, x i ^ 2) ≤ ∑ i, ∑ j, A i j * x i * x j := by
  let y := fun i => x i / z i
  have hy (i : ι) : z i * y i = x i := by
    dsimp [y]
    field_simp [(hz i).ne']
  have hpair (i j : ι) :
      A i j * z i * z j * (y i ^ 2 + y j ^ 2) ≤ 2 * (A i j * x i * x j) := by
    rw [← hy i, ← hy j]
    by_cases hij : i = j
    · subst j
      ring_nf
      exact le_rfl
    · have hcoef : 0 ≤ -A i j * z i * z j :=
        mul_nonneg (mul_nonneg (neg_nonneg.mpr (hoff i j hij)) (hz i).le) (hz j).le
      nlinarith only [mul_nonneg hcoef (sq_nonneg (y i - y j))]
  have hleft : (∑ i, ∑ j, A i j * z i * z j * y i ^ 2) = eigenvalue * (∑ i, x i ^ 2) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = z i * y i ^ 2 * (∑ j, A i j * z j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = eigenvalue * x i ^ 2 := by rw [hvec i, ← hy i]; ring
  have hright : (∑ i, ∑ j, A i j * z i * z j * y j ^ 2) = eigenvalue * (∑ i, x i ^ 2) := by
    rw [Finset.sum_comm]
    refine Eq.trans ?_ hleft
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hA j i]
    ring
  have htotal := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpair i j
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, hleft, hright] at htotal
  linarith

/-- The sum of the ordinary imbalance squares of the two rows of a collinear pair. -/
theorem collinear_pair_imbalance_le {t : ℝ} (ht : 0 ≤ t) :
    2 * t / (1 + t) ^ 2 ≤ 1 / 2 := by
  rw [div_le_iff₀ (by positivity : 0 < (1 + t) ^ 2)]
  nlinarith only [sq_nonneg (1 - t)]

/-- The efficiency-weighted imbalance bound for a collinear pair. -/
theorem collinear_pair_weighted_imbalance_le {t : ℝ} (ht : 0 ≤ t) :
    (9 / 4) * t * (1 + t ^ 2) / (1 + t) ^ 4 ≤ 9 / 32 := by
  rw [div_le_iff₀ (by positivity : 0 < (1 + t) ^ 4)]
  nlinarith only [sq_nonneg ((1 - t) ^ 2)]

/-- The exact efficiency deficit for two opposite lines in the four-line frame. -/
theorem opposite_pair_efficiency_gap {a c y : ℝ} (ha : 0 < a) (hc : 0 < c) (hy : 0 < y) :
    2 * (a + c) / (a + c + y) - (a / (a + y / 2) + c / (c + y / 2)) =
      y * (a - c) ^ 2 / (2 * (a + y / 2) * (c + y / 2) * (a + c + y)) := by
  have hsum : a + c + y ≠ 0 := by positivity
  have ha' : a + y / 2 ≠ 0 := by positivity
  have hc' : c + y / 2 ≠ 0 := by positivity
  field_simp [hsum, ha', hc']
  ring

/-- Lower bound the opposite-pair deficit by equalizing the other two lengths
at one when their mean is in `[1/2, 1]` and the opposite lengths sum to at most two. -/
theorem opposite_pair_deficit_ge_at_unit_mean {a x s : ℝ}
    (ha : 0 ≤ a) (hx : 0 ≤ x) (has : a + x ≤ 2) (hs : 1 / 2 ≤ s) (hs' : s ≤ 1) :
    (a - x) ^ 2 / ((a + 1) * (x + 1) * (a + x + 2)) ≤
      s * (a - x) ^ 2 / ((a + s) * (x + s) * (a + x + 2 * s)) := by
  have hs₀ : 0 < s := by linarith
  have hsum : 0 ≤ a + x := add_nonneg ha hx
  have hax : a * x ≤ 1 := by
    nlinarith only [sq_nonneg (a - x),
      mul_nonneg (sub_nonneg.mpr has) (show 0 ≤ 2 + a + x by positivity)]
  have hcoef : 0 ≤ 3 * s - a * x := by linarith
  have hbracket : 0 ≤ (3 * s - a * x) * (a + x) + 2 * s * (1 + s) := by positivity
  have hprod := mul_nonneg (sub_nonneg.mpr hs') hbracket
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hdiff :
      s * (a + 1) * (x + 1) * (a + x + 2) - (a + s) * (x + s) * (a + x + 2 * s) =
        (1 - s) * ((3 * s - a * x) * (a + x) + 2 * s * (1 + s)) := by ring
  have hnonneg : 0 ≤
      s * (a + 1) * (x + 1) * (a + x + 2) - (a + s) * (x + s) * (a + x + 2 * s) := by
    rwa [hdiff]
  nlinarith only [mul_nonneg (sq_nonneg (a - x)) hnonneg]

/-- A low-efficiency row and a small total deficit force a high-efficiency partner. -/
theorem donor_efficiency_of_small_deficit {p₀ p₁ p₂ w₀ w₁ w₂ cap deficit : ℝ}
    (hweight : w₀ + w₁ + w₂ = 1)
    (h₀ : p₀ ≤ 1 - w₀) (h₁ : p₁ ≤ 1 - w₁) (h₂ : p₂ ≤ 1 - w₂)
    (hcap : p₀ ≤ cap) (hdeficit : 2 - (p₀ + p₁ + p₂) ≤ deficit) :
    1 - cap / 2 - 3 * deficit / 2 ≤ p₁ ∨ 1 - cap / 2 - 3 * deficit / 2 ≤ p₂ := by
  rcases le_total w₁ w₂ with h | h
  · left
    linarith
  · right
    linarith

/-- Completing the square in a joint magnitude correction gives its deficit charge. -/
theorem anisotropy_deficit_charge {a x b κ : ℝ} (hκ : a ^ 2 < κ) :
    (a * x + b) ^ 2 - κ * x ^ 2 ≤ κ * b ^ 2 / (κ - a ^ 2) := by
  have hpositive : 0 < κ - a ^ 2 := sub_pos.mpr hκ
  apply (le_div_iff₀ hpositive).mpr
  nlinarith only [sq_nonneg ((κ - a ^ 2) * x - a * b)]

/-- One strengthened row bound suffices for the four-feature comparison. -/
theorem quartet_gain_lt (G : Matrix (Fin 4) (Fin 4) ℝ) (hrank : G.rank ≤ 2)
    (F : Fin 4 → ℝ) (A K M : ℝ) (hK : 0 ≤ K) (i₀ : Fin 4)
    (hrow : ∀ i, F i ≤ A + K * (rowEfficiency G i - 2 / 3))
    (hstrong : F i₀ < M + K * rowEfficiency G i₀) :
    (∑ i, F i) < 3 * A + M := by
  let δ := A - 2 * K / 3 - M
  have hsum : (∑ i, (F i + if i = i₀ then δ else 0)) <
      ∑ i, (A + K * (rowEfficiency G i - 2 / 3)) := by
    apply Finset.sum_lt_sum
    · intro i _
      by_cases hi : i = i₀
      · subst i
        simp only [if_true]
        dsimp [δ]
        linarith
      · simpa [hi] using hrow i
    · refine ⟨i₀, Finset.mem_univ _, ?_⟩
      simp only [if_true]
      dsimp [δ]
      linarith
  have hright : (∑ i, (A + K * (rowEfficiency G i - 2 / 3))) =
      4 * A + K * ((∑ i, rowEfficiency G i) - 8 / 3) := by
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    ring_nf
    simp
  rw [Finset.sum_add_distrib, hright] at hsum
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at hsum
  have hp : (∑ i, rowEfficiency G i) ≤ 2 :=
    (sum_rowEfficiency_le_rank G).trans (by exact_mod_cast hrank)
  have hk := mul_le_mul_of_nonneg_left hp hK
  dsimp [δ] at hsum
  linarith

/-- A second row can absorb the slack in the strengthened first row bound. -/
theorem quartet_gain_lt_with_pair_slack (G : Matrix (Fin 4) (Fin 4) ℝ)
    (hrank : G.rank ≤ 2) (F : Fin 4 → ℝ) (A K M ε : ℝ) (hK : 0 ≤ K)
    (hgap : M ≤ A - 2 * K / 3) {i j : Fin 4} (hij : i ≠ j)
    (hrow : ∀ k, F k ≤ A + K * (rowEfficiency G k - 2 / 3))
    (hstrong : F i < M + K * rowEfficiency G i + ε)
    (hslack : F j ≤ A + K * (rowEfficiency G j - 2 / 3) - ε) :
    (∑ k, F k) < 3 * A + M := by
  let adjusted k := F k - (if k = i then ε else 0) + (if k = j then ε else 0)
  have hadjusted : adjusted i < M + K * rowEfficiency G i := by
    simp [adjusted, hij]
    linarith
  have hrows : ∀ k, adjusted k ≤ A + K * (rowEfficiency G k - 2 / 3) := by
    intro k
    by_cases hi : k = i
    · subst k
      linarith
    · by_cases hj : k = j
      · subst k
        simp [adjusted, hij.symm]
        linarith
      · simpa [adjusted, hi, hj] using hrow k
  have hsum : (∑ k, adjusted k) = ∑ k, F k := by
    simp [adjusted, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simpa only [hsum] using quartet_gain_lt G hrank adjusted A K M hK i hrows hadjusted

private theorem normalized_rowNormSq_eq {n : ℕ}
    (G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hdiag : ∀ i, G i i = 1) (i : Fin (n + 1)) :
    rowNormSq G i = (∑ j ∈ Finset.univ.erase i, G i j ^ 2) + 1 := by
  unfold rowNormSq
  rw [← Finset.sum_erase_add Finset.univ (fun j => G i j ^ 2) (Finset.mem_univ i), hdiag]
  simp

/-- The first packing lower bound from the normalized Gram matrix. -/
theorem first_cap_lower {n : ℕ} (hn : 0 < n) (G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hrank : G.rank ≤ n) (c : ℝ) (hc : 0 ≤ c) (hdiag : ∀ i, G i i = 1)
    (hoff : ∀ i j, i ≠ j → |G i j| ≤ c) : (1 : ℝ) / n ≤ c := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hD : 0 < 1 + (n : ℝ) * c ^ 2 := by positivity
  have hp (i : Fin (n + 1)) : 1 / (1 + (n : ℝ) * c ^ 2) ≤ rowEfficiency G i := by
    have hsum := normalized_rowNormSq_eq G hdiag i
    have hpos : 0 < rowNormSq G i := by
      rw [hsum]
      linarith [Finset.sum_nonneg (s := Finset.univ.erase i) (fun j _ => sq_nonneg (G i j))]
    have hbound : rowNormSq G i ≤ 1 + (n : ℝ) * c ^ 2 := by
      rw [hsum]
      calc
        _ ≤ (∑ _j ∈ Finset.univ.erase i, c ^ 2) + 1 := by
          apply add_le_add_right
          apply Finset.sum_le_sum
          intro j hj
          have hij : i ≠ j := fun h => (Finset.mem_erase.mp hj).1 h.symm
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (G i j)) (hoff i j hij) 2
        _ = _ := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i)]
          simp [nsmul_eq_mul, add_comm]
    unfold rowEfficiency
    rw [hdiag, one_pow]
    exact one_div_le_one_div_of_le hpos hbound
  have htotal : ((n : ℝ) + 1) / (1 + (n : ℝ) * c ^ 2) ≤ (n : ℝ) := calc
    _ = ∑ _i : Fin (n + 1), 1 / (1 + (n : ℝ) * c ^ 2) := by
      simp [nsmul_eq_mul]
      ring
    _ ≤ ∑ i, rowEfficiency G i := Finset.sum_le_sum fun i _ => hp i
    _ ≤ (G.rank : ℝ) := sum_rowEfficiency_le_rank G
    _ ≤ (n : ℝ) := by exact_mod_cast hrank
  have hs : (1 : ℝ) ^ 2 ≤ ((n : ℝ) * c) ^ 2 := by
    nlinarith [(div_le_iff₀ hD).mp htotal]
  have hnC : (1 : ℝ) ≤ (n : ℝ) * c := by
    simpa using abs_le_of_sq_le_sq hs (mul_nonneg hnR.le hc)
  exact (div_le_iff₀ hnR).mpr (by simpa [mul_comm] using hnC)

/-- Every absolute off-diagonal saturates the first cap. -/
theorem first_cap_forces_offdiag {n : ℕ} (hn : 0 < n)
    (G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hrank : G.rank ≤ n)
    (hdiag : ∀ i, G i i = 1) (hoff : ∀ i j, i ≠ j → |G i j| ≤ (1 : ℝ) / n) :
    ∀ i j, i ≠ j → |G i j| = (1 : ℝ) / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let c := (1 : ℝ) / n
  have hc : 0 < c := one_div_pos.mpr hnR
  have hnorm (i : Fin (n + 1)) : 0 < rowNormSq G i := by
    rw [normalized_rowNormSq_eq G hdiag i]
    exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_lt_one
  have hsq (i j : Fin (n + 1)) (hj : j ∈ Finset.univ.erase i) : G i j ^ 2 ≤ c ^ 2 := by
    have hij : i ≠ j := fun heq => (Finset.mem_erase.mp hj).1 heq.symm
    have habs : |G i j| ≤ c := hoff i j hij
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hsums (i : Fin (n + 1)) :
      (∑ _j ∈ Finset.univ.erase i, c ^ 2) = (n : ℝ) * c ^ 2 := by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp [nsmul_eq_mul]
  have hbase (i : Fin (n + 1)) : 1 / (1 + (n : ℝ) * c ^ 2) ≤ rowEfficiency G i := by
    unfold rowEfficiency
    rw [hdiag, one_pow]
    apply one_div_le_one_div_of_le (hnorm i)
    rw [normalized_rowNormSq_eq G hdiag i, add_comm]
    exact add_le_add_left ((Finset.sum_le_sum (hsq i)).trans_eq (hsums i)) 1
  intro i j hij
  apply le_antisymm (hoff i j hij)
  by_contra hnot
  have hlt : |G i j| < c := lt_of_not_ge hnot
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ j⟩
  have hstrictSq : G i j ^ 2 < c ^ 2 := by
    nlinarith [sq_abs (G i j),
      mul_pos (sub_pos.mpr hlt) (add_pos_of_pos_of_nonneg hc (abs_nonneg (G i j)))]
  have hstrictRow : rowNormSq G i < 1 + (n : ℝ) * c ^ 2 := by
    rw [normalized_rowNormSq_eq G hdiag i, add_comm]
    exact add_lt_add_left ((Finset.sum_lt_sum (hsq i) ⟨j,hj,hstrictSq⟩).trans_eq (hsums i)) 1
  have hstrict : 1 / (1 + (n : ℝ) * c ^ 2) < rowEfficiency G i := by
    unfold rowEfficiency
    rw [hdiag, one_pow]
    exact one_div_lt_one_div_of_lt (hnorm i) hstrictRow
  have hden : 0 < 1 + (n : ℝ) * c ^ 2 := by positivity
  have htotal : (∑ _i : Fin (n + 1), 1 / (1 + (n : ℝ) * c ^ 2)) = (n : ℝ) := calc
    _ = ((n : ℝ) + 1) / (1 + (n : ℝ) * c ^ 2) := by
      simp [nsmul_eq_mul]
      ring
    _ = _ := by
      apply (div_eq_iff hden.ne').2
      dsimp [c]
      field_simp [hnR.ne']
  have hsum := Finset.sum_lt_sum (fun i _ => hbase i) ⟨i,Finset.mem_univ i,hstrict⟩
  rw [htotal] at hsum
  have hR : (G.rank : ℝ) ≤ n := by exact_mod_cast hrank
  linarith [sum_rowEfficiency_le_rank G]

def columnNormSq {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) (i : Fin m) : ℝ :=
  ∑ r, W r i ^ 2

/-- A cap on the normalized inner products of `n+1` nonzero columns in dimension `n`. -/
theorem first_cap_lower_for_columns {n : ℕ} (hn : 0 < n)
    (W : Matrix (Fin n) (Fin (n + 1)) ℝ) (hne : ∀ i, 0 < columnNormSq W i)
    (c : ℝ) (hc : 0 ≤ c)
    (hcap : ∀ i j, i ≠ j → |∑ r, W r i * W r j| ≤
      c * Real.sqrt (columnNormSq W i) * Real.sqrt (columnNormSq W j)) :
    (1 : ℝ) / n ≤ c := by
  let length := fun i => Real.sqrt (columnNormSq W i)
  let U : Matrix (Fin n) (Fin (n + 1)) ℝ := fun r i => W r i / length i
  have hlength (i : Fin (n + 1)) : 0 < length i := Real.sqrt_pos.2 (hne i)
  have hG (i j : Fin (n + 1)) : (U.transpose * U) i j =
      (∑ r, W r i * W r j) / (length i * length j) := by
    change (∑ r, (W r i / length i) * (W r j / length j)) = _
    simp_rw [div_mul_div_comm, div_eq_mul_inv, ← Finset.sum_mul]
  have hdiag (i : Fin (n + 1)) : (U.transpose * U) i i = 1 := by
    have hlengthSq : length i ^ 2 = columnNormSq W i := Real.sq_sqrt (hne i).le
    simp only [hG, ← pow_two, hlengthSq]
    exact div_self (hne i).ne'
  have hrank : (U.transpose * U).rank ≤ n :=
    (Matrix.rank_mul_le_right _ _).trans (by simpa using U.rank_le_card_height)
  apply first_cap_lower hn (U.transpose * U) hrank c hc hdiag
  intro i j hij
  have hden : 0 < length i * length j := mul_pos (hlength i) (hlength j)
  rw [hG, abs_div, abs_of_pos hden, div_le_iff₀ hden]
  simpa [length, mul_assoc] using hcap i j hij

/-- A cap below the first threshold permits at most `n` represented features. -/
theorem active_columns_le_below_first_cap {n m : ℕ} (hn : 0 < n)
    (W : Matrix (Fin n) (Fin m) ℝ) {c : ℝ} (hc : 0 ≤ c) (hsmall : c < (1 : ℝ) / n)
    (hcap : ∀ i j, i ≠ j → |∑ r, W r i * W r j| ≤
      c * Real.sqrt (columnNormSq W i) * Real.sqrt (columnNormSq W j)) :
    (Finset.univ.filter (fun i => 0 < columnNormSq W i)).card ≤ n := by
  classical
  by_contra h
  let active := Finset.univ.filter (fun i => 0 < columnNormSq W i)
  have hcard : Fintype.card (Fin (n + 1)) ≤ active.card := by
    simp only [Fintype.card_fin]
    change ¬ active.card ≤ n at h
    omega
  obtain ⟨f,hf⟩ := Function.Embedding.exists_of_card_le_finset hcard
  let U : Matrix (Fin n) (Fin (n + 1)) ℝ := fun r i => W r (f i)
  have hpos (i : Fin (n + 1)) : 0 < columnNormSq U i :=
    (Finset.mem_filter.mp (hf ⟨i, rfl⟩)).2
  have hcapU (i j : Fin (n + 1)) (hij : i ≠ j) :
      |∑ r, U r i * U r j| ≤ c * Real.sqrt (columnNormSq U i) * Real.sqrt (columnNormSq U j) :=
    hcap (f i) (f j) (fun h => hij (f.injective h))
  exact (not_le_of_gt hsmall) (first_cap_lower_for_columns hn U hpos c hc hcapU)

end

#print axioms sum_rowEfficiency_le_trace
#print axioms sum_outer_rowEfficiency
#print axioms corank_one_stress
#print axioms projector_weighted_imbalance_le
#print axioms weighted_projector_near_bonus
#print axioms endpoint_pair_mixture_lower
#print axioms nonpositive_offset_gain_derivative_nonneg
#print axioms inactive_own_input_moment_extensions
#print axioms gain_margin_ge_of_moment_bounds
#print axioms reciprocal_midpoint_le_average
#print axioms weighted_scale_completion
#print axioms sum_rowEfficiency_le_rank
#print axioms sum_gain_lt_of_row_budgets
#print axioms three_edge_determinant_budget
#print axioms three_edge_negative_radius_sq_le
#print axioms two_block_quadratic_budget
#print axioms collinear_pair_imbalance_le
#print axioms collinear_pair_weighted_imbalance_le
#print axioms opposite_pair_efficiency_gap
#print axioms opposite_pair_deficit_ge_at_unit_mean
#print axioms donor_efficiency_of_small_deficit
#print axioms anisotropy_deficit_charge
#print axioms quartet_gain_lt
#print axioms quartet_gain_lt_with_pair_slack
#print axioms first_cap_lower
#print axioms first_cap_forces_offdiag
#print axioms first_cap_lower_for_columns
#print axioms active_columns_le_below_first_cap

end MAIS.O4RowEfficiency
