module

public import LogRank.SkylarkPreimage
public import LogRank.SkylarkTransfer
public import LogRank.Ivory

/-! A single lifted test recovers an arbitrary number of columns at once, retaining a possible top-degree direction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Skylark

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Sobolev Fold
variable {Z V I : Type} [Fintype Z] [Fintype V] [Fintype I] {d s k m j n N : ℕ}
    {P H A B C : Op Z d} {f u v x a : Coef Z d} {L η ξ b r : ℝ}


open Amber (old)
variable {w : Coef (Aux Z d) d}

theorem assemble (hf : Jade.Input m k L η ξ f P) (ha : en a ≤ 1)
    (hh : Contractive H) (he : H = vecMulVec (up Z d *ᵥ v) a + B)
    (hv : Jade.Target P η v) (hz : v (empty Z d) = 0)
    (hb : 1 ≤ b) (hw : w (empty (Aux Z d) d) = 0) (hn : en (up _ d *ᵥ w) ≤ b^2)
    (hc : central w) (h₀ : (inject d (old Z (Key Z d)))ᵀ *ᵥ w = 0)
    (ht : kernel w * signs Z (Key Z d) hf.length_pos = inject d (old Z (Key Z d)) * B)
    (hl : Cost (hankel w - Ivory.lift (old Z (Key Z d)) P * hankel w) (b^2*η^2))
    (hs : 1 ≤ s) (hd : s ≤ d) :
    L^(2*s) * en (read (down Z d * H) f s) ≤
      160^s * (64*b) * Jade.scale d ξ := by
  let e := old Z (Key Z d)
  have hp := zero_lt_one.trans_le hb
  have hq := blend_target hp (lift_target e hv) hc ((small_down w).trans hn) hl
  have hr := preimage hp hz hw ht he
  apply transfer e (Ivory.lift_input e hf) hq hb (suffix_cost hf.length_pos hb ha) _ _ hs hd
  · rw [hr]
    exact output_short e H a w b hp hh ha hn
  rw [hr]
  exact output_pull e H a w b h₀

end LogRank.Skylark
