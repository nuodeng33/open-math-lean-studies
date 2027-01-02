module

public import LogRank.JadeBilinear
public import LogRank.FoldKernelMass

/-! The two-slot operator estimate uses the extremal test inside the observed range. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jade

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev
variable {Z : Type} [Fintype Z] {d k n s j N m : ℕ}
    {f u v : Coef Z d} {P H B C : Op Z d} {R L X η ξ t : ℝ}


open Fold (size size_sq ray ray_le)

theorem cost_of_pair (hX : 0 ≤ X)
    (h : ∀ x y, en x ≤ 1 → en y ≤ 1 → (x ⬝ᵥ (H *ᵥ y))^2 ≤ X) : Cost H X := by
  intro y
  apply en_dual _ (mul_nonneg hX (en_nn _))
  intro x
  have he : x ⬝ᵥ (H *ᵥ y) = size x * (size y * (ray x ⬝ᵥ (H *ᵥ ray y))) := by
    have hp : (size x • ray x) ⬝ᵥ (H *ᵥ (size y • ray y)) =
        size x * (size y * (ray x ⬝ᵥ (H *ᵥ ray y))) := by
      rw [mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    rwa [expand,expand] at hp
  rw [he,mul_pow,mul_pow,size_sq,size_sq]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h _ _ (ray_le _) (ray_le _)) (en_nn _)) (en_nn _))
  exact le_of_eq (by ring)

theorem Input.operator (a : Input m k L η ξ f P) (h : Suits P η H) :
    Cost (form L (down Z d * H) f) (40^2 * 32 * Jade.scale d ξ) := by
  have hd : 2 ≤ d := by have := a.pos; have := a.order; omega
  apply cost_of_pair (mul_nonneg (by norm_num) (scale_nn _ _))
  intro x y hx hy
  rw [form_apply,mul_pow,← pow_mul]
  apply a.mixed h (by decide) hd
  intro i
  fin_cases i
  · exact hx
  exact hy

theorem prefix_mass (hu : en u ≤ 1) (hj : j ≤ N) :
    Angle.mass (Arc.G u N j) ≤ ((16:ℝ)^j)^2 * ((16^d)^2 * ((d:ℝ)+1)) := by
  obtain ⟨C,he,hc⟩ := Arc.G_origin u hj
  rw [amp_pow] at hc
  rw [← he]
  apply (hc.right_mul (sq_nonneg _) _).trans
  exact mul_le_mul_of_nonneg_left ((Fold.kernel_mass u).trans
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hu)
      (sq_nonneg _))) (sq_nonneg _)

end LogRank.Jade
