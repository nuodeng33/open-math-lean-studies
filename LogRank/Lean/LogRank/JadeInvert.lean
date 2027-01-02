module

public import LogRank.JadeWindow
public import LogRank.JadeTensor

/-! Any bounded preimage chosen after the square observations controls all powers of the unsquared polynomial. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jade

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev
variable {Z : Type} [Fintype Z] {d k n s j N m : ℕ}
    {f u v : Coef Z d} {P H B C : Op Z d} {R L X η ξ t : ℝ}


theorem Input.invert (a : Input m k L η ξ f P) (b : Target P η u)
    (hr : 1 ≤ R) (hc : Cost C ((R/16)^2))
    (he : kernel u * C = H) (hh : Contractive H) (hs : 1 ≤ s) (hs' : s ≤ d) :
    L^(2*s) * en (read (down Z d * H) f s) ≤ 40^s * (2*R) * Jade.scale d ξ := by
  obtain ⟨N,hn,_⟩ := rate_boundary a.price a.fee
  exact transport b.symm hr hc he hh hs (scale_nn _ _) (fun _ hj => a.window b hn hj hs hs')

theorem Input.prefix_read (a : Input m k L η ξ f P) (b : Target P η u) (hj : j ≤ N)
    (hs : 1 ≤ s) (hs' : s ≤ d) :
    L^(2*s) * en (read (down Z d * Arc.G u N j) f s) ≤
      40^s * (32 * 16^j) * Jade.scale d ξ := by
  obtain ⟨C,hC,hc⟩ := Arc.G_origin u hj
  have hp := one_le_pow₀ (n := j) (by norm_num : (1:ℝ) ≤ 16)
  rw [show (32:ℝ) * 16^j = 2*(16*16^j) by ring]
  refine a.invert b (by linarith only [hp]) ?_ hC (Arc.G_short u N j) hs hs'
  rw [amp_pow] at hc
  simpa only [mul_div_cancel_left₀ _ (by norm_num : (16:ℝ) ≠ 0)] using hc

end LogRank.Jade
