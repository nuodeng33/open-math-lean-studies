module

public import TensorFrontiers.TR10.Cubic.Normalize.Extension
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! Maximal isotropic star evaluations follow from the cardinality and a rank bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Normalize

variable {ι κ : Type} [Fintype κ] [DecidableEq κ]

variable [Fintype ι] {p : κ → ι → ℂ} {c : κ → ℂ}
  {S : Finset κ} {i : ι} {B : Finset ι}

def starMatrix (p : κ → ι → ℂ) (S : Finset κ) (B : Finset ι) : Matrix ↥S ↥B ℂ :=
  Matrix.of fun t j => p t.val j.val

def starWeight (p : κ → ι → ℂ) (c : κ → ℂ) (S : Finset κ) (i : ι) : ↥S → ℂ :=
  fun t => c t * p t i

omit [Fintype ι] [DecidableEq κ] in
theorem star_sum (h : cubes c p = 0) (hs : ∀ t, t ∈ S ↔ p t i ≠ 0)
    (j k : ι) : (∑ t ∈ S, c t * p t i * p t j * p t k) = 0 := by
  have he : cubes c p i j k = 0 := by rw [h]; rfl
  unfold cubes tri at he
  rw [← he]
  apply Finset.sum_subset (subset_univ _)
  intro t _ ht
  have hz : p t i = 0 := not_not.mp fun hv => ht ((hs t).mpr hv)
  simp [hz]

omit [Fintype ι] in
theorem star_iso (h : cubes c p = 0) (hs : ∀ t, t ∈ S ↔ p t i ≠ 0)
    (B : Finset ι) :
    ((starMatrix p S B)ᵀ * diagonal (starWeight p c S i)) * starMatrix p S B = 0 := by
  ext j k
  rw [Matrix.mul_apply, Matrix.zero_apply]
  have he := star_sum h hs j k
  rw [← Finset.sum_attach S] at he
  simp only [Matrix.mul_diagonal, transpose_apply, starWeight, starMatrix, of_apply]
  exact (Finset.sum_congr rfl (fun t _ => by ac_rfl)).trans he

theorem weighted_maximal (A : Matrix κ ι ℂ)
    (w : κ → ℂ) (hw : ∀ i, w i ≠ 0)
    (hi : Aᵀ * diagonal w * A = 0)
    (hr : Fintype.card κ ≤ 2 * A.rank) :
    LinearMap.ker (Aᵀ * diagonal w).mulVecLin = LinearMap.range A.mulVecLin := by
  let L := Aᵀ * diagonal w
  have hl : L.rank = A.rank := by
    have hd : (diagonal w).det ≠ 0 := by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => hw i
    rw [show L = _ from rfl, Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hd, Matrix.rank_transpose]
  have hle : LinearMap.range A.mulVecLin ≤ LinearMap.ker L.mulVecLin := by
    rintro _ ⟨u, rfl⟩
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec,
      show L * A = 0 from hi, zero_mulVec]
  symm
  apply Submodule.eq_of_le_of_finrank_le hle
  have hdim := L.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi, Matrix.finrank_range_mulVecLin] at hdim
  rw [Matrix.finrank_range_mulVecLin]
  change finrank ℂ L.mulVecLin.ker ≤ A.rank
  omega

def IsMaximal (p : κ → ι → ℂ) (c : κ → ℂ) (i : ι) (S : Finset κ) (B : Finset ι) : Prop :=
  ∀ y : κ → ℂ, (∀ j ∈ B, (∑ t ∈ S, c t * p t i * p t j * y t) = 0) →
    ∃ a : ι → ℂ, ∀ t ∈ S, y t = ∑ j ∈ B, a j * p t j

omit [Fintype ι] in
theorem maximal_of_rank (h : cubes c p = 0) (hc : ∀ t, c t ≠ 0)
    (hs : ∀ t, t ∈ S ↔ p t i ≠ 0) (hr : S.card ≤ 2 * (starMatrix p S B).rank) :
    IsMaximal p c i S B := by
  let A := starMatrix p S B
  let z := starWeight p c S i
  have hw (t : ↥S) : z t ≠ 0 :=
    mul_ne_zero (hc t) ((hs t).mp t.property)
  have hspan := weighted_maximal A z hw (star_iso h hs B)
    (by rw [Fintype.card_coe]; exact hr)
  intro y hy
  let v : ↥S → ℂ := fun t => y t
  have hv : v ∈ LinearMap.ker (Aᵀ * diagonal z).mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply]
    funext j
    have he := hy j j.property
    rw [← Finset.sum_attach] at he
    simp only [mulVec, dotProduct, Matrix.mul_diagonal, transpose_apply, A, z, v,
      starWeight, starMatrix, of_apply, Pi.zero_apply]
    exact (Finset.sum_congr rfl (fun t _ => by ac_rfl)).trans he
  rw [hspan] at hv
  obtain ⟨a, ha⟩ := hv
  refine ⟨fun j => if hj : j ∈ B then a ⟨j,hj⟩ else 0, fun t ht => ?_⟩
  rw [← Finset.sum_attach B]
  have he : (A *ᵥ a) ⟨t,ht⟩ = y t := congrFun ha ⟨t,ht⟩
  rw [← he, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [dite_eq_left j.property, mul_comm]
  rfl

end TensorFrontiers.TR10.Cubic.Normalize
