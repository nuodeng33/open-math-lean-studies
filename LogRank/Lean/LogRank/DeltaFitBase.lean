module

public import LogRank.NacreBase

/-! Alphabet, rank and retention costs for the two precision parameters. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.DeltaFit

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression
open MatchScale (cutWidth cutScale)

structure Budget (r b k d q e t P₀ : ℕ) : Prop where
  lo : 2 ≤ b
  valid : Nacre.Scale d q e t
  rank : r^2+r ≤ t^e
  width : cutWidth (r^2+r) d t ≤ b^(2*k+1028)
  power : b^16 = t^d
  log : 1 + (t:ℝ)^(4*d+8*q+4) * Real.log ((↑(r^2+r):ℝ)+1) ≤ (P₀:ℝ)^131

end LogRank.DeltaFit
