module

public import LogRank.SkylarkRead

/-! Invert once on the enlarged alphabet. The columns after projection are exactly half of the requested tests. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Skylark

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Sobolev Fold
variable {Z V I : Type} [Fintype Z] [Fintype V] [Fintype I] {d s k m j n N : ℕ}
    {P H A B C : Op Z d} {f u v x a : Coef Z d} {L η ξ b r : ℝ}


variable (e : Z ↪ V) {q : Coef V d} {Q : Op V d}
    {T : Matrix (Key V d) (Key Z d) ℝ}

theorem transfer (hf : Jade.Input m k L η ξ (inject d e *ᵥ f) Q)
    (hv : Jade.Target Q η q) (hb : 1 ≤ b)
    (ht : Cost T ((2*b)^2)) (hp : Contractive (kernel q * T))
    (he : (inject d e)ᵀ * (kernel q * T) = (1/2:ℝ) • H)
    (hs : 1 ≤ s) (hd : s ≤ d) :
    L^(2*s) * en (read (down Z d * H) f s) ≤
      160^s * (64*b) * Jade.scale d ξ := by
  have hT := ht.comp (cost_one (inject_short d e).trans) (sq_nonneg _)
  rw [mul_one,show 2*b = 32*b/16 by ring] at hT
  have hu : Contractive (kernel q * T * (inject d e)ᵀ) :=
    deep_comp hp (inject_short d e).trans
  have hx := hf.invert hv (by linarith only [hb]) hT (Matrix.mul_assoc _ _ _).symm hu hs hd
  have h' : (inject d e)ᵀ * (kernel q * T * (inject d e)ᵀ) =
      (1/2:ℝ) • H * (inject d e)ᵀ := by rw [← Matrix.mul_assoc,he]
  apply (mul_le_mul_of_nonneg_left (recover_read e h' f s)
    (by rw [pow_mul]; positivity : 0 ≤ L^(2*s))).trans
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left hx (by positivity : (0:ℝ) ≤ 4^s)).trans_eq
  rw [show (160:ℝ) = 4*40 by norm_num, mul_pow]
  ring

end LogRank.Skylark
