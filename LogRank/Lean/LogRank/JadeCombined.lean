module

public import LogRank.JadeDecay

/-! Simultaneous full tensor, independent unit-vector and two-band estimates from just the square measurements. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jade

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev
variable {Z : Type} [Fintype Z] {d k n s j N m : ℕ}
    {f u v : Coef Z d} {P H B C : Op Z d} {R L X η ξ t : ℝ}


def Active (d j : ℕ) (ε η : ℝ) :=
  ε^2 * ((d:ℝ)+1) * ((4^d)^2*((16:ℝ)^j)^2) ≤ η^2

def Bounds (u f : Coef Z d) (L ξ : ℝ) (N j : ℕ) : Prop :=
  (∀ s, 1 ≤ s → s ≤ d →
    L^(2*s) * en (read (down Z d * Arc.G u N j) f s) ≤
      40^s * (32 * 16^j) * Jade.scale d ξ) ∧
  (∀ s, 1 ≤ s → s ≤ d → ∀ x : Fin s → Coef Z d, (∀ i, en (x i) ≤ 1) →
    L^(2*s) * evaluate (down Z d * Arc.G u N j) f x ^ 2 ≤
      40^s * 32 * Jade.scale d ξ) ∧
  ∀ i ≤ j, 4^j * Angle.mass (panel u N i j L f) ≤
    16^i * 16^j * (16^d * √((d:ℝ)+1)) * (40^2 * 32 * Jade.scale d ξ)

theorem Active.mono {ε : ℝ} (h : Active d j ε η) : ε^2 ≤ η^2 := by
  apply le_trans _ h
  refine (le_mul_of_one_le_right (sq_nonneg ε)
    (le_add_of_nonneg_left (Nat.cast_nonneg d))).trans ?_
  exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (one_le_pow₀ (by norm_num))) (one_le_pow₀ (one_le_pow₀ (by norm_num))))

theorem Input.combined (a : Input m k L η ξ f P) {ε : ℝ} (b : Target P ε u)
    (hj : j ≤ N) (hr : Active d j ε η) : Bounds u f L ξ N j := by
  have b' : Target P η u := ⟨b.small,b.symm,b.close.weaken hr.mono⟩
  obtain ⟨C,hC,hc⟩ := Arc.G_origin u hj
  rw [amp_pow] at hc
  have h := suits b.symm b.close hC (Arc.G_short u N j) hc hr
  refine ⟨fun _ hs hs' => a.prefix_read b' hj hs hs',
    fun _ hs hs' => a.mixed h hs hs',?_⟩
  intro i hi
  apply (mul_le_mul_of_nonneg_left
    ((panel_mass _ _ _ _ _ _).trans ((a.cross b' h hi hj).trans
      (mul_le_mul_of_nonneg_right (bill_bound _ _ _) (mul_nonneg (by norm_num) (scale_nn _ _)))))
    (by positivity : (0:ℝ) ≤ 4^j)).trans_eq
  have he : (4:ℝ)^j * 4^j = 16^j := by rw [← mul_pow]; norm_num
  linear_combination ((16:ℝ)^i * (16^d * √((d:ℝ)+1)) * (40^2 * 32 * Jade.scale d ξ)) * he

end LogRank.Jade
