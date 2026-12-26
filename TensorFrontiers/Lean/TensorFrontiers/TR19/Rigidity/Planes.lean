module

public import TensorFrontiers.TR19.Rigidity.Frames
public import StructureCompetition.BinaryMode.Global

/-! Restriction to every plane through a full slice realizes the sharp binary theorem. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition.BinaryMode TensorFrontiers.TR19.Pencil
open scoped RealInnerProductSpace Matrix TensorProduct Classical

namespace TensorFrontiers.TR19.Rigidity

open TensorFrontiers.TR19.Square (Family Controls weight)

variable {k p : ℕ}


open StructureCompetition

def act (B : Matrix (Fin p) (Fin p) ℝ) : Vec p →ₗ[ℝ] Vec p :=
  Matrix.toEuclideanLin Bᵀ

theorem act_apply (B : Matrix (Fin p) (Fin p) ℝ) (z : Vec p) :
    (act B z).ofLp = z.ofLp ᵥ* B := by
  exact Matrix.mulVec_transpose B z.ofLp

theorem act_sq (B : Matrix (Fin p) (Fin p) ℝ) (i : Fin p) :
    ‖act B (standard p i)‖ ^ 2 = vecSq (B i) := by
  rw [← sq_vec, act_apply]
  simp only [standard, EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.ofLp_single]
  rw [Matrix.single_one_vecMul]
  rfl

def plane (A : Family k p) (e v : Vec k) : BinaryMode.Tensor p p :=
  BinaryMode.combine (act (slice A v)) (act (slice A e))

theorem plane_apply (A : Family k p) (e v : Vec k) (u : Vec 2) (z : Vec p) :
    plane A e v (u ⊗ₜ[ℝ] z) = act (slice A (u 0 • v + u 1 • e)) z := by
  rw [plane, combine_apply, slice_add, slice_smul, slice_smul]
  simp [act, map_add, map_smul]

theorem plane_fst (A : Family k p) (e v : Vec k) (z : Vec p) :
    plane A e v (standard 2 0 ⊗ₜ[ℝ] z) = act (slice A v) z := by
  simp [plane, combine_apply, standard, EuclideanSpace.basisFun_apply,
    EuclideanSpace.single]

theorem plane_snd (A : Family k p) (e v : Vec k) (z : Vec p) :
    plane A e v (standard 2 1 ⊗ₜ[ℝ] z) = act (slice A e) z := by
  simp [plane, combine_apply, standard, EuclideanSpace.basisFun_apply,
    EuclideanSpace.single]

theorem plane_energy (A : Family k p) (e v : Vec k) :
    energy (plane A e v) = matSq (slice A v) + matSq (slice A e) := by
  rw [energy_products _ (standard 2) (standard p), Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [plane_fst, plane_snd, act_sq, matSq]

theorem plane_bound (hp : 0 < p) {A : Family k p} (h : Controls A 1)
    {e v : Vec k} (he : ‖e‖ = 1) (hv : ‖v‖ = 1) (hve : ⟪v, e⟫ = 0) :
    BinaryMode.spectral (plane A e v) ≤ 1 := by
  apply (spectral_le_iff hp _ _).mpr
  intro u hu z hz
  have hn : vecSq (u 0 • v + u 1 • e).ofLp = 1 := by
    rw [sq_vec, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hve,
      norm_smul, norm_smul, he, hv, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
    simpa using (show u 0 ^ 2 + u 1 ^ 2 = 1 by rw [← binary_sq, hu, one_pow])
  rw [plane_apply]
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← sq_vec, act_apply]
  have hh := h _ hn z.ofLp
  rw [sq_vec z, hz, one_mul] at hh
  exact hh

/-- Every plane containing a full slice is a binary global minimizer.
Only oddness and equality in the multi-slice bound are assumed. -/
theorem sharp_plane (hp : Odd p) {A : Family k p} (h : Controls A 1)
    (hw : weight A = k * (p - 1 : ℝ) + 1)
    {e v : Vec k} (he : ‖e‖ = 1) (ha : matSq (slice A e) = p)
    (hv : ‖v‖ = 1) (hve : ⟪v, e⟫ = 0) :
    BinaryMode.spectral (plane A e v) = 1 ∧
    matSq (slice A v) = p - 1 ∧ GlobalMinimum (plane A e v) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.pos
  have hc : 0 < 2 * (p : ℝ) - 1 := by linarith
  have ht := slice_floor hp h hw v hv
  have hs := plane_bound hp.pos h he hv hve
  have hl := odd_energy_le hp (plane A e v)
  have heq := plane_energy A e v
  rw [ha] at heq
  have eq : BinaryMode.spectral (plane A e v) = 1 := by
    apply le_antisymm hs
    apply (sq_le_sq₀ zero_le_one (BinaryMode.spectral_nonneg hp.pos _)).mp
    apply le_of_mul_le_mul_left _ hc
    linarith only [heq, hl, ht]
  rw [eq, one_pow, mul_one] at hl
  have hn : plane A e v ≠ 0 := by
    intro hz
    have h0 := (energy_zero_iff _).mpr hz
    linarith only [heq, ht, hc, h0]
  refine ⟨eq, by linarith only [heq, ht, hl], (odd_classification hp hn).mpr ?_⟩
  rw [OneLoss, eq, one_pow, mul_one]
  linarith only [hl, ht, heq]

theorem null_first (hp : Odd p) {A : Family k p} {e v : Vec k}
    (hs : BinaryMode.spectral (plane A e v) = 1)
    (hh : matSq (slice A v) = p - 1) (hg : GlobalMinimum (plane A e v)) :
    ∃ z, ‖z‖ = 1 ∧ plane A e v (standard 2 0 ⊗ₜ[ℝ] z) = 0 := by
  obtain ⟨u,z,hu,hz,huz⟩ := BinaryMode.zero_product hp (plane A e v)
  have hl := (odd_classification hp hg.1).mp hg
  have hform (y : Vec p) :
      ‖y‖ ^ 2 - ‖act (slice A v) y‖ ^ 2 = ⟪u, standard 2 0⟫ ^ 2 * ⟪z,y⟫ ^ 2 := by
    have q := defect_identity hp.pos hl hu hz huz (standard 2 0) y
    rwa [hs, (standard 2).orthonormal.1, plane_fst, one_pow, mul_one, one_mul, one_mul,
      mul_pow] at q
  have hsums := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => hform (standard p i))
  simp only [Finset.sum_sub_distrib, (standard p).orthonormal.1, one_pow, act_sq,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, ← Finset.mul_sum, (standard p).sum_sq_inner_left, hz] at hsums
  change (p : ℝ) - matSq (slice A v) = _ at hsums
  rw [hh] at hsums
  have hz0 := hform z
  rw [real_inner_self_eq_norm_sq, hz, one_pow, one_pow, mul_one] at hz0
  refine ⟨z,hz,?_⟩
  rw [plane_fst, ← norm_eq_zero]
  nlinarith only [hsums,hz0]

end TensorFrontiers.TR19.Rigidity
