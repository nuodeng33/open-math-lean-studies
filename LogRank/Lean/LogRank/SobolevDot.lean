module

public import LogRank.SobolevPairing

/-! Pull the filtered pairing back to the original word coordinates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Sobolev

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {Z : Type} [Fintype Z] {d k h s N : ℕ}
    {f v : Coef Z d} {t η X b ξ ρ : ℝ} {G H P B : Op Z d}

variable {ε : ℝ}

theorem dot_bound (hx : ∀ m ≤ N, en (filterAt v m *ᵥ down Z d *ᵥ f) ≤ (16:ℝ)^m * X)
    (hf : en f ≤ 1) (hv : en v ≤ 1) (hz : f (empty Z d) = 0)
    (hX : 0 ≤ X) (he : 0 < ε) (hN : 1 ≤ 16^N * ε) :
    (f ⬝ᵥ v)^2 ≤ 130*((4:ℝ)^d)^2*(ε+X) := by
  let q := kernel v *ᵥ Jet.one Z d
  let y := down Z d *ᵥ f
  have hq : q = up Z d *ᵥ hankel v *ᵥ Jet.one Z d := by
    unfold q
    rw [kernel,
      ← mulVec_mulVec,up_one,← mulVec_mulVec]
  have hq' : en q ≤ ((4:ℝ)^d)^2 := by
    rw [hq]
    exact (up_cost _).trans (mul_le_of_le_one_right (sq_nonneg _) ((hankel_norm _).trans hv))
  have h0 : (y ⬝ᵥ (filterAt v 0 *ᵥ q))^2 ≤ X * ((4:ℝ)^d)^2 := by
    rw [dot_stage]
    exact (dot_control _ _ (hx 0 (Nat.zero_le _)) hq').trans_eq (by simp)
  have hy : en y ≤ 1 := (down_short f).trans hf
  have hr := dot_tail hx hy hX he hN q rfl
  have ha : f ⬝ᵥ v = y ⬝ᵥ (q-filterAt v 0 *ᵥ q) + y ⬝ᵥ (filterAt v 0 *ᵥ q) := by
    rw [← dotProduct_add,sub_add_cancel,hq]
    unfold y
    rw [adjoint,up_symm,mulVec_mulVec,left,one_mulVec]
    exact (hankel_singleton f v hz).symm
  rw [ha]
  apply (scalar_square _ _).trans
  have hge : (1:ℝ) ≤ (4^d:ℝ)^2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  linarith only [h0,hr,mul_le_mul_of_nonneg_left hge (add_nonneg he.le hX),
    mul_nonneg he.le (sq_nonneg ((4:ℝ)^d))]

end LogRank.Square.Fast.Sobolev
