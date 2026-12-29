module

public import RankCompetition.TR05.JetClusterMidEvenParts

/-! A supply using 4 private receiving rows for each low source. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster.MidEven

variable {A q s : ℕ}

theorem Range.pack4 (H : Range A q s) (hl : 7*s ≤ A) :
    Nonempty (Supply A q s 4) := by
  have hq := H.wide
  have hs := H.room
  have hp := H.pos
  have ha := H.inner
  let t := 19*q/80
  let z := q-4*t
  let x := (3*q-15)/8
  have ht : 80*t ≤ 19*q ∧ 19*q ≤ 80*t+79 := by dsimp [t];omega
  have hz : 4*t+z=q ∧ z ≤ t := by dsimp [z];omega
  have hx : 2*x ≤ q := by dsimp [x];omega
  refine mixed (by decide) (by decide) (by omega) (by omega) (by omega)
    4 t z x (by decide) (by decide) hz.2 hx (by omega) ?_ ?_
  · norm_num
    omega
  intro i
  norm_num [pieces,tip]
  have hu := i.isLt
  have hx' : 8*x ≤ 3*q-15 ∧ 3*q ≤ 8*x+22 := by dsimp [x];omega
  split <;> omega

end RankCompetition.TR05.Jet.Cluster.MidEven
