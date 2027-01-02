module

public import LogRank.JadeSum
public import LogRank.JadeFactor
public import LogRank.ArcBridgeBoth

/-! The price of the simultaneous preimage is linear and is paid once for the entire tensor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jade

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev
variable {Z : Type} [Fintype Z] {d k n s j N m : ℕ}
    {f u v : Coef Z d} {P H B C : Op Z d} {R L X η ξ t : ℝ}


theorem transport (hu : central u) (hr : 1 ≤ R) (hc : Cost C ((R/16)^2))
    (he : kernel u * C = H) (hh : Contractive H) (hs : 1 ≤ s) (hx : 0 ≤ X)
    (ha : ∀ j ≤ N+1, L^(2*s) * en (read (letter (Q u) * bandDial u N (bandTime j)) f s) ≤ 16^j * X) :
    L^(2*s) * en (read (down Z d * H) f s) ≤ 40^s * (2*R) * X := by
  obtain ⟨A,hA,ha'⟩ := factor hu hr hc he hh N
  have hb := Arc.factor_rate (by norm_num) (ha'.transp (by norm_num)) s
  rw [← hA,read_reshape]
  refine (mul_le_mul_of_nonneg_left (hb _) (show 0 ≤ L^(2*s) by rw [pow_mul]; positivity)).trans ?_
  rw [mul_left_comm (L^(2*s))]
  apply (mul_le_mul_of_nonneg_left
    (dial_read (zero_lt_one.trans_le hr) hs hx ha) (by positivity : (0:ℝ) ≤ 10^s)).trans_eq
  rw [show (40:ℝ) = 10*4 by norm_num, mul_pow]
  ring

end LogRank.Jade
