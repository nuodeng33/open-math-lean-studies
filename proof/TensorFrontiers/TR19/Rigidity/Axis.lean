module

public import TensorFrontiers.TR19.Rigidity.Planes
public import StructureCompetition.BinaryMode.PartialComplex

/-! The exceptional binary normal forms glue along one output isometry. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition.BinaryMode TensorFrontiers.TR19.Pencil
open scoped RealInnerProductSpace Matrix TensorProduct Classical

namespace TensorFrontiers.TR19.Rigidity

open TensorFrontiers.TR19.Square (Family Controls weight)

variable {k p : ℕ}


open StructureCompetition

theorem chart (hp : Odd p) {A : Family k p} (h : Controls A 1)
    (hw : weight A = k * (p - 1 : ℝ) + 1)
    {e v : Vec k} (he : ‖e‖ = 1) (ha : matSq (slice A e) = p)
    (hv : ‖v‖ = 1) (hve : ⟪v, e⟫ = 0) :
    ∃ (U : Vec p ≃ₗᵢ[ℝ] Vec p) (J : Vec p →ₗ[ℝ] Vec p) (z : Vec p),
      ‖z‖ = 1 ∧ PartialComplex J z ∧
      (∀ y, U y = act (slice A e) y) ∧ ∀ y, U (J y) = act (slice A v) y := by
  obtain ⟨hs, hh, hg⟩ := sharp_plane hp h hw he ha hv hve
  obtain ⟨z,hz,hzero⟩ := null_first hp hs hh hg
  have hen : energy (plane A e v) = 2 * (p : ℝ) - 1 := by
    rw [plane_energy, ha, hh]
    ring
  obtain ⟨U,J,hJ,hform⟩ := exceptional_slices hp.pos hs hen hz hzero
  have h01 : ⟪standard 2 0,standard 2 1⟫ = 0 := (standard 2).orthonormal.2 (by decide)
  refine ⟨U,J,z,hz,hJ,fun y => ?_,fun y => ?_⟩
  · simpa [plane_snd, real_inner_self_eq_norm_sq, (standard 2).orthonormal.1,
      h01] using (hform (standard 2 1) y).symm
  · rw [real_inner_comm] at h01
    simpa [plane_fst, real_inner_self_eq_norm_sq, (standard 2).orthonormal.1,
      h01] using (hform (standard 2 0) y).symm

/-- A common frame for all exceptional pencils. Once the image of the
distinguished direction is fixed, the other maps are forced by linearity. -/
structure AxisData (A : Family k p) (e : Vec k) (U : Vec p ≃ₗᵢ[ℝ] Vec p) : Prop where
  unit : ‖e‖ = 1
  full : ∀ y, U y = act (slice A e) y
  sharp : ∀ v, ‖v‖ = 1 → ⟪v,e⟫ = 0 →
    ∃ z, ‖z‖ = 1 ∧
      PartialComplex (U.symm.toLinearEquiv.toLinearMap.comp (act (slice A v))) z

theorem common_axis (hk : 2 ≤ k) (hp : Odd p) {A : Family k p} (h : Controls A 1)
    (hw : weight A = k * (p - 1 : ℝ) + 1) :
    ∃ (e : Vec k) (U : Vec p ≃ₗᵢ[ℝ] Vec p), AxisData A e U := by
  obtain ⟨u,hu,ha⟩ := Square.exists_full_slice (by omega) hp A h hw
  let e : Vec k := WithLp.toLp 2 u
  have he : ‖e‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← sq_vec, one_pow]
    exact hu
  have ha' : matSq (slice A e) = p := ha
  let i : Fin k := ⟨0, by omega⟩
  let j : Fin k := ⟨1, by omega⟩
  obtain ⟨b,hb⟩ := basis_at (finrank_vec k) i he
  have hj : ⟪b j,e⟫ = 0 := by
    rw [← hb]
    exact b.orthonormal.2 (by simp [j,i])
  obtain ⟨U,_,_,_,_,hU,_⟩ := chart hp h hw he ha' (b.orthonormal.1 j) hj
  refine ⟨e,U,he,hU,?_⟩
  intro v hv hve
  obtain ⟨V,J,z,hz,hJ,hV,hvJ⟩ := chart hp h hw he ha' hv hve
  have hVU : V = U := by
    ext y : 1
    exact (hV y).trans (hU y).symm
  subst V
  refine ⟨z,hz,?_⟩
  have hi : U.symm.toLinearEquiv.toLinearMap.comp (act (slice A v)) = J := by
    ext y : 1
    change U.symm (act (slice A v) y) = J y
    rw [← hvJ, U.symm_apply_apply]
  rwa [hi]

end TensorFrontiers.TR19.Rigidity
