module

public import LogRank.ArcBandSymm
public import LogRank.ArcBandDot

/-! Sharp spectral bands, separate compressed products and the final dot estimate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Matrix Jet Compression
open scoped Classical
variable {Z : Type} [Fintype Z] {d j m N : ℕ} {v : Coef Z d}

theorem bandMix_residual (hv : central v) (hj : j ≤ N) (hm : j ≤ m) :
    PairCost (G v N j * (link Z d - bandMix v N j) -
      G v N j * (link Z d - bandMix v N j) * kronecker (G v N m) (G v N m))
        (32*reg m*(amp j)^2) := by
  rw [Matrix.mul_sub,Matrix.sub_mul,bandMix_left v N le_rfl,
    bandMix_right v N hm,sub_sub_sub_cancel_right]
  exact G_change hv hj m

end LogRank.Square.Fast.Arc
