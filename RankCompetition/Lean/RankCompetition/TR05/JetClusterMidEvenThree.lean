module

public import RankCompetition.TR05.JetClusterMidEvenParts

/-! A supply using 3 private receiving rows for each low source. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster.MidEven

variable {A q s : ℕ}

theorem Range.pack3 (H : Range A q s) (hl : 6*s ≤ A) (hu : A < 7*s) :
    Nonempty (Supply A q s 3) := by
  have hq := H.wide
  have hs := H.room
  have hp := H.pos
  have ha := H.three hu
  let t := (13*q+8)/48
  let z := q-3*t
  let x := (2*q-9)/6
  have ht : 48*t ≤ 13*q+8 ∧ 13*q ≤ 48*t+39 := by dsimp [t];omega
  have hz : 3*t+z=q ∧ z ≤ t := by dsimp [z];omega
  have hx : 2*x ≤ q := by dsimp [x];omega
  refine mixed (by decide) (by decide) (by omega) (by omega) (by omega)
    3 t z x (by decide) (by decide) hz.2 hx (by omega) ?_ ?_
  · norm_num
    omega
  intro i
  norm_num [pieces,tip]
  have hu := i.isLt
  have hx' : 6*x ≤ 2*q-9 ∧ 2*q ≤ 6*x+14 := by dsimp [x];omega
  split <;> omega

end RankCompetition.TR05.Jet.Cluster.MidEven
