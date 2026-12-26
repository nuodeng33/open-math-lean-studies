module

public import RankCompetition.NR01.FluxTree

/-! Exact sign test for the h polynomial, with denominators cleared. -/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.NR01.Flux.Packed.H

def terms : Terms := [
  ⟨-217,1,0⟩,
  ⟨5,0,2⟩,
  ⟨19,0,1⟩,
  ⟨112,0,0⟩,
  ⟨362,0,3⟩,
  ⟨465,0,4⟩,
  ⟨664,2,0⟩,
  ⟨668,1,1⟩,
  ⟨1101,1,2⟩]

private noncomputable def lower : Tree := .leaf
private noncomputable def upper : Tree := (.hor (.ver (.hor (.ver .leaf .leaf) .leaf) .leaf) .leaf)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem result (u v : ℝ) (hp : u^2 + v^2 + v ≤ 2) : 0 ≤ evalP (u^2) v terms :=
  on_disk (B:=2^35) (m:=5) (n:=4) (t:=lower) (s:=upper)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) u v hp

end RankCompetition.NR01.Flux.Packed.H
