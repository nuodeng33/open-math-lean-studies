module

public import LogRank.JadeSuffix

/-! A coefficient direction chosen inside the observed range can itself be used as the new spectral target. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jade

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev
variable {Z : Type} [Fintype Z] {d k n s j N m : ℕ}
    {f u v : Coef Z d} {P H B C : Op Z d} {R L X η ξ t : ℝ}


def Suits (P : Op Z d) (η : ℝ) (H : Op Z d) : Prop :=
  ∀ x : Coef Z d, en x ≤ 1 →
    let v := down Z d *ᵥ H *ᵥ x
    Target P η v ∧ en (up Z d *ᵥ v) ≤ 1 ∧ v (empty Z d) = 0

theorem suits {ε r : ℝ} (hu : central u)
    (hp : Cost (hankel u - P*hankel u) (ε^2))
    (he : kernel u * C = H) (hh : Contractive H) (hc : Cost C (r^2))
    (hr : ε^2 * ((d:ℝ)+1) * ((4^d)^2*r^2) ≤ η^2) : Suits P η H := by
  intro x hx v
  have hs : en (H *ᵥ x) ≤ 1 := (hh x).trans hx
  have hv : en v ≤ 1 := (down_short _).trans hs
  have hi : up Z d *ᵥ v = H *ᵥ x := by unfold v; rw [mulVec_mulVec,Sobolev.left,one_mulVec]
  rw [hi]
  let y := up Z d *ᵥ C *ᵥ x
  have h : v = hankel u *ᵥ y := by
    unfold v y
    rw [← he,kernel,← mulVec_mulVec,← mulVec_mulVec,← mulVec_mulVec,
      mulVec_mulVec,Sobolev.right,one_mulVec]
  refine ⟨⟨hv,?_,?_⟩,hs,?_⟩
  · rw [h]; exact hu.hankel y
  · rw [h]
    apply extend hp
    have hy : en y ≤ ((4:ℝ)^d)^2*r^2 :=
      (up_cost _).trans (mul_le_mul_of_nonneg_left
        ((hc x).trans (mul_le_of_le_one_right (sq_nonneg _) hx)) (sq_nonneg _))
    exact (mul_le_mul_of_nonneg_left hy (by positivity)).trans hr
  rw [h,hankel_out]

end LogRank.Jade
