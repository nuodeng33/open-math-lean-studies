module

public import MAISSelectionEndpoint
public import MAISSelectionRelativeFlow
public import Mathlib.Analysis.InnerProductSpace.Spectrum

@[expose] public section

/-!
# O5: Rayleigh-gap estimate for the quadratic operators of the faces

The spectral theorem turns the squared norm of the tangential Rayleigh
residual into the finite spectral variance. A common gap works for any
finite family of faces, even when the face spaces have different dimensions.
-/

open Filter InnerProductSpace
open scoped BigOperators Topology

namespace MAIS.SelectionFaceRayleigh

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On the unit sphere this is the Rayleigh quotient. -/
def rayleigh (A : E →ₗ[ℝ] E) (x : E) : ℝ := inner ℝ (A x) x

/-- The tangential residual of the quadratic form on the unit sphere. -/
def residual (A : E →ₗ[ℝ] E) (x : E) : E := A x - rayleigh A x • x

private theorem sum_repr_sq {J : Type*} [Fintype J]
    (b : OrthonormalBasis J ℝ E) (x : E) :
    ∑ j, (b.repr x j) ^ 2 = ‖x‖ ^ 2 := by
  simpa only [b.repr_apply_apply] using b.sum_sq_inner_right x

variable [FiniteDimensional ℝ E]

/-- The Rayleigh quotient is the mean of the eigenvalues with the squared
orthonormal coordinates as weights. -/
theorem rayleigh_eq_weighted_eigenvalues (A : E →ₗ[ℝ] E) (hA : A.IsSymmetric) (x : E) :
    ∑ i, ((hA.eigenvectorBasis rfl).repr x i) ^ 2 * hA.eigenvalues rfl i = rayleigh A x := by
  let b := hA.eigenvectorBasis rfl
  let a := hA.eigenvalues rfl
  have ha (i : Fin (Module.finrank ℝ E)) : b.repr (A x) i = a i * b.repr x i :=
    hA.eigenvectorBasis_apply_self_apply rfl x i
  calc
    _ = ∑ i, inner ℝ (A x) (b i) * inner ℝ (b i) x := by
      apply Finset.sum_congr rfl
      intro i _
      change (b.repr x i) ^ 2 * a i = _
      rw [real_inner_comm (b i) (A x), ← b.repr_apply_apply, ← b.repr_apply_apply, ha]
      ring
    _ = _ := b.sum_inner_mul_inner (A x) x

/-- The squared residual is the spectral second moment about the chosen
scalar, whether or not that scalar is an eigenvalue. -/
theorem residual_sq_eq_weighted_deviation (A : E →ₗ[ℝ] E) (hA : A.IsSymmetric)
    (x : E) (r : ℝ) :
    ‖A x - r • x‖ ^ 2 = ∑ i, ((hA.eigenvectorBasis rfl).repr x i) ^ 2 *
      (hA.eigenvalues rfl i - r) ^ 2 := by
  let b := hA.eigenvectorBasis rfl
  let a := hA.eigenvalues rfl
  have hp (i : Fin (Module.finrank ℝ E)) :
      b.repr (A x - r • x) i = (a i - r) * b.repr x i := by
    rw [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply,
      show b.repr (A x) i = a i * b.repr x i from hA.eigenvectorBasis_apply_self_apply rfl x i,
      smul_eq_mul, sub_mul]
  calc
    ‖A x - r • x‖ ^ 2 = ∑ i, (b.repr (A x - r • x) i) ^ 2 :=
      (sum_repr_sq b _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      change _ = (b.repr x i) ^ 2 * (a i - r) ^ 2
      rw [hp]
      ring

/-- The half-gap controls the squared Rayleigh residual on a unit vector.
The reference scalar may be outside the spectrum. -/
theorem halfGap_mul_abs_rayleigh_sub_le_residual_sq (A : E →ₗ[ℝ] E)
    (hA : A.IsSymmetric) (x : E) (hx : ‖x‖ = 1) (c h : ℝ) (hh : 0 < h)
    (hsep : ∀ i, hA.eigenvalues rfl i = c ∨ h ≤ |hA.eigenvalues rfl i - c|)
    (hnear : |rayleigh A x - c| ≤ h / 2) :
    (h / 2) * |rayleigh A x - c| ≤ ‖residual A x‖ ^ 2 := by
  let b := hA.eigenvectorBasis rfl
  have hw : ∑ i, (b.repr x i) ^ 2 = 1 := by
    rw [sum_repr_sq b x, hx, one_pow]
  have hs := MAIS.SelectionEndpoint.halfGap_mul_abs_le_variance
    Finset.univ (fun i => (b.repr x i) ^ 2) (hA.eigenvalues rfl)
    (rayleigh A x) c h (fun _ _ => sq_nonneg _) hw
    (rayleigh_eq_weighted_eigenvalues A hA x) hh (fun i _ => hsep i) hnear
  rw [residual, residual_sq_eq_weighted_deviation A hA]
  exact hs

/-- If the reference scalar is separated from every eigenvalue, even a
nearby Rayleigh quotient has squared residual at least the squared half-gap. -/
theorem halfGap_sq_le_residual_sq_of_all_eigenvalues_separated (A : E →ₗ[ℝ] E)
    (hA : A.IsSymmetric) (x : E) (hx : ‖x‖ = 1) (c h : ℝ) (hh : 0 < h)
    (hsep : ∀ i, h ≤ |hA.eigenvalues rfl i - c|)
    (hnear : |rayleigh A x - c| ≤ h / 2) :
    (h / 2) ^ 2 ≤ ‖residual A x‖ ^ 2 := by
  let b := hA.eigenvectorBasis rfl
  let a := hA.eigenvalues rfl
  have hw : ∑ i, (b.repr x i) ^ 2 = 1 := by
    rw [sum_repr_sq b x, hx, one_pow]
  rw [residual, residual_sq_eq_weighted_deviation A hA]
  calc
    (h / 2) ^ 2 = ∑ i, (b.repr x i) ^ 2 * (h / 2) ^ 2 := by
      rw [← Finset.sum_mul, hw, one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      change (b.repr x i) ^ 2 * (h / 2) ^ 2 ≤
        (b.repr x i) ^ 2 * (a i - rayleigh A x) ^ 2
      have hh' : h / 2 ≤ |a i - rayleigh A x| := by
        have hm := abs_sub_le (a i) (rayleigh A x) c
        have hsep' : h ≤ |a i - c| := hsep i
        linarith
      have hs := pow_le_pow_left₀ (half_pos hh).le hh' 2
      rw [sq_abs] at hs
      exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)

section Family

variable {F : Type*} [Fintype F] {H : F → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
  [∀ i, FiniteDimensional ℝ (H i)]

/-- A finite collection of self-adjoint face operators shares the same
positive half-gap for any reference value. The bound also distinguishes
faces on which that value is absent from the spectrum. -/
theorem exists_uniform_rayleigh_gap (A : ∀ i, H i →ₗ[ℝ] H i)
    (hA : ∀ i, (A i).IsSymmetric) (c : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i x, ‖x‖ = 1 → |rayleigh (A i) x - c| ≤ δ →
      (|rayleigh (A i) x - c| ≤ (1 / δ) * ‖residual (A i) x‖ ^ 2) ∧
      ((¬ Module.End.HasEigenvalue (A i) c) → δ ^ 2 ≤ ‖residual (A i) x‖ ^ 2) := by
  classical
  let b (k : Σ i : F, Fin (Module.finrank ℝ (H i))) : ℝ :=
    (hA k.1).eigenvalues rfl k.2 - c
  obtain ⟨h, hh, hgap⟩ := MAIS.SelectionRelativeFlow.exists_positive_face_gap b
  have hsep (i : F) (j : Fin (Module.finrank ℝ (H i))) (hne : (hA i).eigenvalues rfl j ≠ c) :
      h ≤ |(hA i).eigenvalues rfl j - c| := by
    simpa [b, Real.norm_eq_abs] using hgap ⟨i, j⟩ (sub_ne_zero.mpr hne)
  refine ⟨h / 2, half_pos hh, fun i x hx hnear => ⟨?_, ?_⟩⟩
  · have hineq := halfGap_mul_abs_rayleigh_sub_le_residual_sq (A i) (hA i) x hx c h hh
      (fun j => or_iff_not_imp_left.mpr (hsep i j)) hnear
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (half_pos hh), mul_comm]
    exact hineq
  · intro hnone
    apply halfGap_sq_le_residual_sq_of_all_eigenvalues_separated (A i) (hA i) x hx c h hh
      (fun j => hsep i j (fun he => hnone (he ▸ (hA i).hasEigenvalue_eigenvalues rfl j))) hnear

/-- If the Rayleigh quotient tends to a reference value and the tangential
residual tends to zero, every eventually occupied face has that eigenvalue. -/
theorem eventually_hasEigenvalue_of_residual_tendsto_zero
    (A : ∀ i, H i →ₗ[ℝ] H i) (hA : ∀ i, (A i).IsSymmetric) (c : ℝ)
    {T : Type*} {l : Filter T} (face : T → F) (x : (t : T) → H (face t))
    (hx : ∀ᶠ t in l, ‖x t‖ = 1)
    (hq : Tendsto (fun t => rayleigh (A (face t)) (x t)) l (𝓝 c))
    (hr : Tendsto (fun t => ‖residual (A (face t)) (x t)‖) l (𝓝 0)) :
    ∀ᶠ t in l, Module.End.HasEigenvalue (A (face t)) c := by
  obtain ⟨δ, hδ, hbound⟩ := exists_uniform_rayleigh_gap A hA c
  have hnear : ∀ᶠ t in l, |rayleigh (A (face t)) (x t) - c| ≤ δ := by
    filter_upwards [Metric.tendsto_nhds.mp hq δ hδ] with t ht
    exact le_of_lt (by simpa only [Real.dist_eq] using ht)
  filter_upwards [hx, hnear, hr.eventually_lt_const hδ] with t hu ht hres
  by_contra hn
  have hlarge := (hbound (face t) (x t) hu ht).2 hn
  have hsmall := (sq_lt_sq₀ (norm_nonneg _) hδ.le).mpr hres
  exact (not_lt_of_ge hlarge) hsmall

end Family

#print axioms rayleigh_eq_weighted_eigenvalues
#print axioms residual_sq_eq_weighted_deviation
#print axioms halfGap_mul_abs_rayleigh_sub_le_residual_sq
#print axioms halfGap_sq_le_residual_sq_of_all_eigenvalues_separated
#print axioms exists_uniform_rayleigh_gap
#print axioms eventually_hasEigenvalue_of_residual_tendsto_zero

end
end MAIS.SelectionFaceRayleigh
