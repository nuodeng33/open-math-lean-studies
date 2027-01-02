module

public import LogRank.FrostScale

/-! Physical witness scale and the larger base for rank descent. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Nacre

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression MatchScale

structure Scale (d q e t : ℕ) : Prop where
  lower : 1 ≤ q
  upper : q ≤ d
  room : MatchScale.Room d 0 t
  more : MatchScale.Room (d+q) 0 t
  ample : ∃ u : ℕ, 0 < u ∧ q*u ≤ t ∧ 256*(8*d*u) ≤ MatchScale.length d ∧
    2^(MatchScale.height d (e/(q*u)+1)) ≤ t^q

end LogRank.Nacre
