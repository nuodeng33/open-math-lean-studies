module

public import RankCompetition.TR05.JetClusterMidEvenParts

/-! A supply using 2 private receiving rows for each low source. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster.MidEven

variable {A q s : ℕ}

theorem Range.pack2 (H : Range A q s) (hl : 5*s ≤ A) (hu : A < 6*s) :
    Nonempty (Supply A q s 2) := by
  have hq := H.wide
  have hs := H.room
  have hp := H.pos
  have ha := H.two hu
  let t := 19*q/60
  let z := q-3*t
  let x := (q-6)/4
  have ht : 60*t ≤ 19*q ∧ 19*q ≤ 60*t+59 := by dsimp [t];omega
  have hz : 3*t+z=q ∧ z ≤ t := by dsimp [z];omega
  have hx : 2*x ≤ q := by dsimp [x];omega
  refine mixed (by decide) (by decide) (by omega) (by omega) (by omega)
    3 t z x (by decide) (by decide) hz.2 hx (by omega) ?_ ?_
  · norm_num
    omega
  intro i
  norm_num [pieces,tip]
  have hu := i.isLt
  have hx' : 4*x ≤ 1*q-6 ∧ 1*q ≤ 4*x+9 := by dsimp [x];omega
  split <;> omega

end RankCompetition.TR05.Jet.Cluster.MidEven
