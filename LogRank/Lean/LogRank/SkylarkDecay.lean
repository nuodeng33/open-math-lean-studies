module

public import LogRank.SkylarkRow

/-! The later index no longer appears in the unweighted bound on the full rectangle of coefficients. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Skylark

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Sobolev Fold
variable {Z V I : Type} [Fintype Z] [Fintype V] [Fintype I] {d s k m j n N : ℕ}
    {P H A B C : Op Z d} {f u v x a : Coef Z d} {L η ξ b r : ℝ}


open Jade (Input Target Active form)

theorem price {i : ℕ} (hu : en u ≤ 1) (hi : i ≤ N) :
    amplitude d (2*Angle.mass (Arc.G u N i)) ≤ 8 * 16^i * (16^d*((d:ℝ)+1)) := by
  let M := ((16:ℝ)^i)^2 * ((16^d)^2 * ((d:ℝ)+1))
  have hm : 1 ≤ M := by
    unfold M
    exact one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (one_le_pow₀ (by norm_num))) (one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (one_le_pow₀ (by norm_num))) (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  have hx : max 1 (2*Angle.mass (Arc.G u N i)) ≤ 4*M := by
    apply max_le (by linarith only [hm])
    exact (mul_le_mul_of_nonneg_left (Jade.prefix_mass hu hi) zero_le_two).trans
      (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 4) (zero_le_one.trans hm))
  apply le_of_sq_le_sq _ (by positivity)
  rw [amplitude_sq]
  exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq (by unfold M; ring)

def fee (d : ℕ) (ξ : ℝ) := (160:ℝ)^2 * 512 * (16^d*((d:ℝ)+1)) * Jade.scale d ξ

theorem rectangle (hf : Input m k L η ξ f P) {ε : ℝ} (hu : Target P ε u)
    {i : ℕ} (hi : i ≤ j) (hj : j ≤ N) (hr : Active d j ε η) :
    Angle.mass (Arc.G u N i * form L (down Z d) f * Arc.G u N j) ≤ 16^i * fee d ξ := by
  apply (one_side hf hu hj hr (Arc.G_ortho u N i) (Arc.G_nested' u N hi)).trans
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (price hu.small (hi.trans hj)) (by norm_num : (0:ℝ) ≤ 64))
    (by norm_num : (0:ℝ) ≤ 160^2)) (Jade.scale_nn d ξ))
  exact le_of_eq (by unfold fee; ring)

theorem decay (hf : Input m k L η ξ f P) {ε : ℝ} (hu : Target P ε u)
    {i : ℕ} (hi : i ≤ j) (hj : j ≤ N) (hr : Active d j ε η) :
    Angle.mass (Jade.panel u N i j L f) ≤ 16^i * fee d ξ :=
  (Jade.panel_mass _ _ _ _ _ _).trans (rectangle hf hu hi hj hr)

end LogRank.Skylark
