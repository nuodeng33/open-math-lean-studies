module

public import LogRank.BrookDriver
public import LogRank.BrookFirePair

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Equiv Finset Matrix Jet Compression Real
open scoped Classical ComplexConjugate

variable {I J : Type} [Fintype I] {d k m n : ℕ} {F G : FieldOf I}

variable {M : Matrix I (I × I) ℝ} {r : ℝ} {w V' b' a g' : I → ℝ}

namespace PeakStep

theorem scalar_mark {Z z H h D X Y S : ℝ}
    (hz : 0 ≤ z) (hZ : 0 ≤ Z) (hh : 0 ≤ h) (hH : 0 ≤ H)
    (hd : z - (Z+z)/2^140 ≤ D) (hx : Z ≤ X)
    (hy : 2*(1/2^130)*Y ≤ (1/2^130)^2*Z + S) (hs : S ≤ (h+H)/2^260) :
    z + 2*Z - (z+Z+h+H)/2^120 ≤ 2*(D+X-Y) := by
  rw [show (2:ℝ)^260 = (2^130)^2 from pow_mul 2 130 2] at hs
  norm_num at hd hy hs ⊢
  linarith only [hd,hx,hy,hs,hz,hZ,hh,hH]

theorem scalar_observe {Z z H h p R A : ℝ} (hz : 0 ≤ z)
    (hp : A ≤ √(H*p)) (hr : |R| ≤ 1024*√(H+h)*√Z) (he : R = A - H) :
    H ≤ √(H*p) + 1024*√(H+h)*√(Z+z) := by
  have hu := hr.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right hz)) (by positivity))
  linarith only [(abs_le.mp hu).1,he,hp]

theorem pair (d : ℕ) (F G : FieldOf I) :
    bracket d F G ≤ √(sqMean d F * sqMean d G) := by
  have hh := sum_bracket_bound d (fun _ : Unit => F) (fun _ => G)
  rw [Real.sqrt_mul (sqMean_nn _)]
  apply (le_abs_self _).trans
  simpa only [vsq,Fintype.sum_unique] using hh

end PeakStep

end LogRank.Square.Fast.Brook
