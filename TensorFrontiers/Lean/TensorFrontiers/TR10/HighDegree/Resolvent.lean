module

public import TensorFrontiers.TR10.HighDegree.Generic

/-! The dimension of the inverse-action span dominates the cyclic dimension. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.HighDegree

variable {d n r : ℕ}

theorem regular (X : Sq r) (h : X.det ≠ 0) : IsUnit X :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)

theorem inv_regular {X : Sq r} (h : X.det ≠ 0) : X⁻¹.det ≠ 0 := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  exact inv_ne_zero h

theorem cancel_left {X : Sq r} (h : X.det ≠ 0) (v : Space r) :
    X⁻¹ *ᵥ X *ᵥ v = v := by
  rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), one_mulVec]

theorem cancel_right {X : Sq r} (h : X.det ≠ 0) (v : Space r) :
    X *ᵥ X⁻¹ *ᵥ v = v := by
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), one_mulVec]

theorem commute_inv {X A : Sq r} (h : X.det ≠ 0) (he : Commute X A) :
    Commute X⁻¹ A := by
  have hi := isUnit_iff_ne_zero.mpr h
  show X⁻¹ * A = A * X⁻¹
  calc
    _ = X⁻¹ * (A * (X * X⁻¹)) := by rw [mul_nonsing_inv _ hi, mul_one]
    _ = _ := by rw [← mul_assoc A, ← he.eq, mul_assoc X, ← mul_assoc,
      nonsing_inv_mul _ hi, one_mul]

/-- A linear subspace containing all nearby resolvents contains their power sequence. -/
theorem orbit_of_resolvent (A : Sq r) (v : Space r) (P : Plane r)
    (hp : ∀ t : ℂ, ((1 : Sq r) + t • A).det ≠ 0 →
      ((1 : Sq r) + t • A)⁻¹ *ᵥ v ∈ P) :
    orbit A v ≤ P := by
  let X : ℂ → Sq r := fun t => (1 : Sq r) + t • A
  have ht : Tendsto X (𝓝[≠] (0 : ℂ)) (𝓝 (1 : Sq r)) := by
    have hc : Continuous X := by unfold X; fun_prop
    simpa [X] using (hc.continuousWithinAt (s := {0}ᶜ) (x := 0)).tendsto
  have hreg : ∀ᶠ t in 𝓝[≠] (0 : ℂ), (X t).det ≠ 0 :=
    ((continuous_id.matrix_det.tendsto _).comp ht).eventually_ne (by simp)
  have hinv : Tendsto (fun t => (X t)⁻¹) (𝓝[≠] (0 : ℂ)) (𝓝 (1 : Sq r)) := by
    have hi : ContinuousAt Ring.inverse (1 : Sq r).det := by
      rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv by funext z; exact Ring.inverse_eq_inv z]
      exact tendsto_id.inv₀ (by simp)
    have hht := (continuousAt_matrix_inv _ hi).tendsto.comp ht
    rw [show (1 : Sq r)⁻¹ = 1 by simp] at hht
    exact hht
  have hlim (u : Space r) (hu : ∀ᶠ t in 𝓝[≠] (0 : ℂ), (X t)⁻¹ *ᵥ u ∈ P) :
      u ∈ P := by
    have hc : Continuous (fun B : Sq r => B *ᵥ u) :=
      continuous_id.matrix_mulVec continuous_const
    have hh := P.isClosed_of_finiteDimensional.mem_of_tendsto ((hc.tendsto _).comp hinv) hu
    simpa using hh
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  apply hlim
  induction k with
  | zero =>
    filter_upwards [hreg] with t h
    rw [pow_zero, one_mulVec]
    exact hp t h
  | succ k ih =>
    let w := A^k *ᵥ v
    have hw : w ∈ P := hlim w ih
    filter_upwards [ih, hreg, self_mem_nhdsWithin] with t ht' hd hn
    have ht0 : t ≠ 0 := hn
    have hh : (X t)⁻¹ *ᵥ (X t *ᵥ w) ∈ P := by rw [cancel_left hd]; exact hw
    have he : X t *ᵥ w = w + t • (A^(k+1) *ᵥ v) := by
      rw [show X t = 1 + t • A from rfl, add_mulVec, one_mulVec, smul_mulVec]
      change w + t • (A *ᵥ A^k *ᵥ v) = _
      rw [mulVec_mulVec, ← pow_succ']
    rw [he, mulVec_add, mulVec_smul] at hh
    have ha := P.smul_mem t⁻¹ (P.sub_mem hh (show (X t)⁻¹ *ᵥ w ∈ P from ht'))
    rwa [add_sub_cancel_left, inv_smul_smul₀ ht0] at ha

namespace System

variable {T : Tensor d n} {F : Frame T r} (S : System F)

/-- The family obtainable by varying the value of one reference covector. -/
def reach (i : Fin d) (v : Space r) : Plane r :=
  Submodule.span ℂ {w | ∃ z, (S.R i z).det ≠ 0 ∧ (S.R i z)⁻¹ *ᵥ v = w}

theorem reach_orbit {i : Fin d} (hi : Available F i) (v : Space r) (u : Space n) :
    orbit (S.R i u) v ≤ S.reach i v := by
  apply orbit_of_resolvent
  intro t ht
  have he : S.R i (S.c + t • u) = 1 + t • S.R i u := by
    rw [map_add, map_smul, S.R_base hi]
  exact Submodule.subset_span ⟨S.c + t • u, by rw [he]; exact ht, by rw [he]⟩

end System

end TensorFrontiers.TR10.HighDegree
