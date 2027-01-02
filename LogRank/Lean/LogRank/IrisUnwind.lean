module

public import LogRank.IrisTail

/-! Recover the original signed pairing from one set of prefix bounds, without a loss in the exponent. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Iris

open Finset Matrix Jet Compression Moment Square Square.Fast Brook
open scoped Classical
open Arc Sobolev
variable {Z : Type} [Fintype Z] {d N j : ℕ} {g u : Coef Z d} {X : ℝ}

theorem unwind
    (hx : ∀ m ≤ N, en ((stem Z d * G u N m)ᵀ *ᵥ g) ≤ ((16:ℝ)^m * X)^2)
    (hg : en g ≤ 1) (hu : en u ≤ 1) (hz : g (Jet.empty Z d) = 0) (hX : 0 ≤ X) :
    |g ⬝ᵥ u| ≤ (16^N:ℝ)⁻¹ + N*(16*X) + X*4^d := by
  let p := kernel u *ᵥ Jet.one Z d
  let y := down Z d *ᵥ g
  have hp : p = up Z d *ᵥ hankel u *ᵥ Jet.one Z d := by
    unfold p
    rw [kernel,← mulVec_mulVec,up_one,← mulVec_mulVec]
  have hb (m : ℕ) (hm : m ≤ N) : en (G u N m *ᵥ y) ≤ ((16:ℝ)^m * X)^2 := by
    have h := hx m hm
    rwa [G_stem u hm,transpose_mul,G_symm,down_symm,← mulVec_mulVec] at h
  have he : g ⬝ᵥ u = y ⬝ᵥ (p-G u N 0 *ᵥ p) + y ⬝ᵥ (G u N 0 *ᵥ p) := by
    rw [← dotProduct_add,sub_add_cancel,hp]
    unfold y
    rw [adjoint,up_symm,mulVec_mulVec,Sobolev.left,one_mulVec]
    exact (hankel_singleton g u hz).symm
  rw [he]
  apply (abs_add_le _ _).trans
  apply add_le_add (pair_tail hb ((down_short g).trans hg) hX p rfl)
  have hs : en p ≤ ((4:ℝ)^d)^2 := by
    rw [hp]
    exact (up_cost _).trans (mul_le_of_le_one_right (sq_nonneg _) ((hankel_norm _).trans hu))
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,adjoint,G_symm,mul_pow]
  exact (dot_control _ _ (hb 0 (Nat.zero_le _)) hs).trans_eq (by simp)

end LogRank.Iris
