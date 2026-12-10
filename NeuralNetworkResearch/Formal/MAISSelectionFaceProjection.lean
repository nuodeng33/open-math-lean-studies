import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Tactic

/-!
# O5: eigenspace projection and transfer of the face gradient

This module uses the actual orthogonal projection onto the kernel of the
shifted face operator. The face angular equation and error estimates are inputs.
-/

open Set Submodule
open scoped InnerProductSpace

namespace MAIS.SelectionFaceProjection

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
def eigenspace (A : E →L[ℝ] E) (eigenvalue : ℝ) : Submodule ℝ E :=
  LinearMap.ker (A.toLinearMap - eigenvalue • LinearMap.id)

omit [FiniteDimensional ℝ E] in
theorem mem_eigenspace {A : E →L[ℝ] E} {eigenvalue : ℝ} {w : E} :
    w ∈ eigenspace A eigenvalue ↔ A w = eigenvalue • w := by
  simp [eigenspace, LinearMap.mem_ker, sub_eq_zero]

omit [FiniteDimensional ℝ E] in
def tangentSpace (K : Submodule ℝ E) (y : E) : Submodule ℝ E := K ⊓ (ℝ ∙ y)ᗮ

def normalizedProjection (K : Submodule ℝ E) (x : E) : E :=
  ‖K.starProjection x‖⁻¹ • K.starProjection x

private theorem starProjection_zero_of_orthogonal (K : Submodule ℝ E) {x : E} (hx : x ∈ Kᗮ) :
    K.starProjection x = 0 := by
  have h : x ∈ LinearMap.ker K.starProjection := by simpa only [ker_starProjection] using hx
  exact LinearMap.mem_ker.mp h

/-- Finite dimensionality gives a positive gap on the orthogonal complement,
including the case in which that complement is zero. -/
theorem orthogonal_gap (A : E →L[ℝ] E) (eigenvalue : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ (eigenspace A eigenvalue)ᗮ, δ * ‖w‖ ≤ ‖A w - eigenvalue • w‖ := by
  let K := eigenspace A eigenvalue
  let S : Set E := (Kᗮ : Set E) ∩ Metric.sphere 0 1
  have hcompact : IsCompact S := (isCompact_sphere (0 : E) 1).inter_left (K.isClosed_orthogonal)
  have hnormalize (w : E) (hw : w ∈ Kᗮ) (hne : w ≠ 0) : ‖w‖⁻¹ • w ∈ S := by
    refine ⟨Submodule.smul_mem _ _ hw, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  by_cases hS : S.Nonempty
  · have hcont : Continuous (fun w : E => ‖A w - eigenvalue • w‖) := by fun_prop
    obtain ⟨u, hu, hmin⟩ := hcompact.exists_isMinOn hS hcont.continuousOn
    have huNorm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu.2
    have hδ : 0 < ‖A u - eigenvalue • u‖ := by
      apply norm_pos_iff.mpr
      intro hzero
      have hK : u ∈ K := mem_eigenspace.mpr (sub_eq_zero.mp hzero)
      have hz : u ∈ (⊥ : Submodule ℝ E) := by
        rw [← K.inf_orthogonal_eq_bot]
        exact ⟨hK, hu.1⟩
      have huZero : u = 0 := by simpa using hz
      simp [huZero] at huNorm
    refine ⟨‖A u - eigenvalue • u‖, hδ, fun w hw => ?_⟩
    by_cases hwzero : w = 0
    · simp [hwzero]
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hwzero
    have hle : ‖A u - eigenvalue • u‖ ≤ ‖A (‖w‖⁻¹ • w) - eigenvalue • (‖w‖⁻¹ • w)‖ := hmin (hnormalize w hw hwzero)
    have heq : A (‖w‖⁻¹ • w) - eigenvalue • (‖w‖⁻¹ • w) = ‖w‖⁻¹ • (A w - eigenvalue • w) := by
      rw [map_smul, smul_sub, smul_comm eigenvalue]
    rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwpos.le), ← div_eq_inv_mul] at hle
    exact (le_div_iff₀ hwpos).1 hle
  · refine ⟨1, one_pos, fun w hw => ?_⟩
    by_cases hwzero : w = 0
    · simp [hwzero]
    · exact (hS ⟨_, hnormalize w hw hwzero⟩).elim

/-- The operator residual controls the distance to its eigenspace. -/
theorem projection_residual_bound (A : E →L[ℝ] E) (eigenvalue : ℝ) (x : E) {δ : ℝ}
    (hδ : 0 < δ) (hgap : ∀ w ∈ (eigenspace A eigenvalue)ᗮ, δ * ‖w‖ ≤ ‖A w - eigenvalue • w‖) :
    ‖x - (eigenspace A eigenvalue).starProjection x‖ ≤ ‖A x - eigenvalue • x‖ / δ := by
  let K := eigenspace A eigenvalue
  let p := K.starProjection x
  have hp : A p = eigenvalue • p := mem_eigenspace.mp (K.starProjection_apply_mem x)
  have h := hgap (x - p) (K.sub_starProjection_mem_orthogonal x)
  rw [map_sub, smul_sub, hp, sub_sub_sub_cancel_right] at h
  exact (le_div_iff₀ hδ).2 (by simpa only [mul_comm] using h)

/-- A unit point within projection residual distance less than one has a unit
normalized projection, at distance at most twice the residual. -/
theorem normalizedProjection_close (K : Submodule ℝ E) {x : E} (hx : ‖x‖ = 1)
    (hclose : ‖x - K.starProjection x‖ < 1) :
    normalizedProjection K x ∈ K ∧ ‖normalizedProjection K x‖ = 1 ∧
      ‖x - normalizedProjection K x‖ ≤ 2 * ‖x - K.starProjection x‖ := by
  let p := K.starProjection x
  have hpn : ‖p‖ ≤ 1 := hx ▸ K.norm_starProjection_apply_le x
  have hdist : 1 - ‖p‖ ≤ ‖x - p‖ := hx ▸ norm_sub_norm_le x p
  have hp : 0 < ‖p‖ := by change ‖x - p‖ < 1 at hclose; linarith
  have h_inv : 0 ≤ ‖p‖⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ hp).2 hpn)
  have hrad : ‖normalizedProjection K x - p‖ = 1 - ‖p‖ := by
    change ‖‖p‖⁻¹ • p - p‖ = _
    rw [show ‖p‖⁻¹ • p - p = (‖p‖⁻¹ - 1) • p by rw [sub_smul, one_smul],
      norm_smul, Real.norm_of_nonneg h_inv,
      sub_mul, inv_mul_cancel₀ hp.ne', one_mul]
  refine ⟨K.smul_mem _ (K.starProjection_apply_mem x), ?_, ?_⟩
  · change ‖‖p‖⁻¹ • p‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
  · have ht := norm_add_le (x - p) (p - normalizedProjection K x)
    rw [sub_add_sub_cancel, norm_sub_rev p (normalizedProjection K x), hrad] at ht
    linarith

/-- A small spectral residual gives a unit vector in the exact eigenspace. -/
theorem normalizedProjection_close_of_gap (A : E →L[ℝ] E) (eigenvalue : ℝ) {x : E} {δ : ℝ}
    (hδ : 0 < δ) (hgap : ∀ w ∈ (eigenspace A eigenvalue)ᗮ, δ * ‖w‖ ≤ ‖A w - eigenvalue • w‖)
    (hx : ‖x‖ = 1) (hsmall : ‖A x - eigenvalue • x‖ / δ < 1) :
    normalizedProjection (eigenspace A eigenvalue) x ∈ eigenspace A eigenvalue ∧
      ‖normalizedProjection (eigenspace A eigenvalue) x‖ = 1 ∧
      ‖x - normalizedProjection (eigenspace A eigenvalue) x‖ ≤ 2 * (‖A x - eigenvalue • x‖ / δ) := by
  have hres := projection_residual_bound A eigenvalue x hδ hgap
  obtain ⟨hy, hunit, hdist⟩ := normalizedProjection_close (eigenspace A eigenvalue) hx (hres.trans_lt hsmall)
  exact ⟨hy, hunit, hdist.trans (mul_le_mul_of_nonneg_left hres (by norm_num))⟩

/-- Tangent vectors at the normalized projection are also perpendicular to the
original point. -/
theorem tangent_orthogonal_point (K : Submodule ℝ E) {x z : E}
    (hz : z ∈ tangentSpace K (normalizedProjection K x)) : inner ℝ x z = 0 := by
  let p := K.starProjection x
  have hzK : z ∈ K := hz.1
  have hpz : inner ℝ p z = 0 := by
    by_cases hp : p = 0
    · simp [hp]
    · have h := mem_orthogonal_singleton_iff_inner_right.mp hz.2
      change inner ℝ (‖p‖⁻¹ • p) z = 0 at h
      rw [real_inner_smul_left] at h
      exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hp))
  have hxz := K.starProjection_inner_eq_zero x z hzK
  rw [inner_sub_left, hpz, sub_zero] at hxz
  exact hxz

/-- The linear part of the angular equation is killed by the tangent projection. -/
theorem tangent_projection_shift_zero (A : E →L[ℝ] E) (hA : A.toLinearMap.IsSymmetric)
    (eigenvalue q : ℝ) (x : E) :
    (tangentSpace (eigenspace A eigenvalue) (normalizedProjection (eigenspace A eigenvalue) x)).starProjection
      (A x - q • x) = 0 := by
  apply starProjection_zero_of_orthogonal
  apply (Submodule.mem_orthogonal' _ _).2
  intro z hz
  have hzA := mem_eigenspace.mp hz.1
  have hxz := tangent_orthogonal_point (eigenspace A eigenvalue) hz
  have hAxz : inner ℝ (A x) z = inner ℝ x (A z) := hA x z
  rw [inner_sub_left, hAxz, hzA, real_inner_smul_right, real_inner_smul_left, hxz]
  ring

/-- Project the angular equation and transfer the ambient gradient to the
normalized projection. The right side has the slow-time speed and the `O(s)` error. -/
theorem projected_gradient_bound (A : E →L[ℝ] E) (hA : A.toLinearMap.IsSymmetric)
    (eigenvalue q : ℝ) (gradient : E → E) {x velocity error : E} {s B L C : ℝ}
    (hx : ‖x‖ = 1) (hs : 0 < s) (hL : 0 ≤ L) (hCs : C * s < 1)
    (hclose : ‖x - (eigenspace A eigenvalue).starProjection x‖ ≤ C * s)
    (hEq : velocity = (2 : ℝ) • (A x - q • x) -
      s • (gradient x - inner ℝ x (gradient x) • x) + error)
    (herr : ‖error‖ ≤ B * s ^ 2)
    (hGrad : ‖gradient (normalizedProjection (eigenspace A eigenvalue) x) - gradient x‖ ≤
      L * ‖x - normalizedProjection (eigenspace A eigenvalue) x‖) :
    ‖(tangentSpace (eigenspace A eigenvalue) (normalizedProjection (eigenspace A eigenvalue) x)).starProjection
      (gradient (normalizedProjection (eigenspace A eigenvalue) x))‖ ≤ ‖velocity‖ / s + (B + 2 * L * C) * s := by
  let K := eigenspace A eigenvalue
  let y := normalizedProjection K x
  let T := tangentSpace K y
  let P := T.starProjection
  have hshift : P (A x - q • x) = 0 := tangent_projection_shift_zero A hA eigenvalue q x
  have hx0 : P x = 0 := by
    apply starProjection_zero_of_orthogonal
    exact (Submodule.mem_orthogonal' _ _).2 fun z hz => tangent_orthogonal_point K hz
  have he : s • P (gradient x) = P error - P velocity := by
    nth_rw 1 [hEq]
    simp only [map_add, map_sub, map_smul, hshift, hx0, smul_zero, sub_zero, zero_sub]
    abel
  have hlocal : ‖P (gradient x)‖ ≤ ‖velocity‖ / s + B * s := by
    refine le_of_mul_le_mul_right ?_ hs
    calc
      _ = ‖s • P (gradient x)‖ := by rw [norm_smul, Real.norm_of_nonneg hs.le, mul_comm]
      _ = ‖P error - P velocity‖ := congrArg norm he
      _ ≤ ‖P error‖ + ‖P velocity‖ := norm_sub_le _ _
      _ ≤ ‖error‖ + ‖velocity‖ := add_le_add (T.norm_starProjection_apply_le _) (T.norm_starProjection_apply_le _)
      _ ≤ (‖velocity‖ / s + B * s) * s := by
        rw [add_mul, div_mul_cancel₀ _ hs.ne']
        nlinarith only [herr]
  have hdist : ‖x - y‖ ≤ 2 * (C * s) :=
    (normalizedProjection_close K hx (hclose.trans_lt hCs)).2.2.trans (by gcongr)
  have hgrad : ‖P (gradient y) - P (gradient x)‖ ≤ L * (2 * (C * s)) := by
    rw [← map_sub]
    exact (T.norm_starProjection_apply_le _).trans (hGrad.trans (mul_le_mul_of_nonneg_left hdist hL))
  have htri : ‖P (gradient y)‖ ≤ ‖P (gradient y) - P (gradient x)‖ + ‖P (gradient x)‖ := by
    simpa only [sub_add_cancel] using norm_add_le (P (gradient y) - P (gradient x)) (P (gradient x))
  exact htri.trans ((add_le_add hgrad hlocal).trans_eq (by ring))

#print axioms orthogonal_gap
#print axioms projection_residual_bound
#print axioms normalizedProjection_close
#print axioms normalizedProjection_close_of_gap
#print axioms tangent_orthogonal_point
#print axioms tangent_projection_shift_zero
#print axioms projected_gradient_bound

end

end MAIS.SelectionFaceProjection
