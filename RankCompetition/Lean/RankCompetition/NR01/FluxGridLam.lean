module

public import RankCompetition.NR01.FluxTree

/-! Exact sign test for the lambda polynomial, with denominators cleared. -/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.NR01.Flux.Packed.Lam

def terms : Terms := [
  ⟨-2032,1,0⟩,
  ⟨-1340,0,2⟩,
  ⟨-933,1,1⟩,
  ⟨-750,0,3⟩,
  ⟨465,0,4⟩,
  ⟨664,2,0⟩,
  ⟨1101,1,2⟩,
  ⟨1430,0,1⟩,
  ⟨1555,0,0⟩]

private noncomputable def lower : Tree := .leaf
private noncomputable def upper : Tree := (.hor (.ver (.hor (.ver (.hor (.ver (.hor (.ver (.hor (.ver (.hor (.ver (.hor (.ver (.hor (.ver (.hor (.ver (.hor (.ver .leaf .leaf) .leaf) .leaf) (.ver .leaf .leaf)) .leaf) (.ver (.hor (.ver .leaf .leaf) .leaf) .leaf)) .leaf) (.ver (.hor (.ver .leaf .leaf) (.ver .leaf .leaf)) .leaf)) .leaf) (.ver (.hor (.ver .leaf .leaf) (.ver .leaf .leaf)) .leaf)) .leaf) (.ver (.hor (.ver (.hor (.ver .leaf .leaf) .leaf) (.hor .leaf (.ver .leaf .leaf))) (.ver .leaf (.hor (.ver .leaf .leaf) (.ver .leaf .leaf)))) .leaf)) .leaf) (.ver (.hor (.ver (.hor (.ver .leaf .leaf) .leaf) (.hor (.ver .leaf .leaf) (.ver .leaf .leaf))) (.ver .leaf (.hor (.ver .leaf .leaf) (.ver .leaf .leaf)))) .leaf)) .leaf) (.ver (.hor (.ver (.hor (.ver .leaf (.hor (.ver .leaf .leaf) .leaf)) .leaf) (.hor (.ver (.hor .leaf (.ver .leaf .leaf)) .leaf) (.ver (.hor (.ver .leaf .leaf) .leaf) .leaf))) (.ver .leaf (.hor (.ver .leaf (.hor .leaf .leaf)) (.ver .leaf .leaf)))) (.hor .leaf (.ver .leaf .leaf)))) .leaf) (.ver (.hor (.ver .leaf (.hor (.ver (.hor (.ver .leaf .leaf) (.ver .leaf .leaf)) .leaf) (.ver (.hor (.ver .leaf .leaf) .leaf) (.hor .leaf (.ver .leaf .leaf))))) (.ver .leaf (.hor (.ver .leaf (.hor (.ver .leaf .leaf) (.ver .leaf .leaf))) .leaf))) (.hor .leaf (.ver (.hor (.ver .leaf .leaf) (.ver (.hor (.ver .leaf .leaf) (.ver .leaf .leaf)) .leaf)) .leaf)))) .leaf) (.ver (.hor (.ver .leaf (.hor (.ver (.hor (.ver (.hor (.ver .leaf .leaf) .leaf) (.hor (.ver .leaf .leaf) (.ver .leaf .leaf))) (.ver .leaf (.hor (.ver .leaf (.hor .leaf .leaf)) .leaf))) (.hor .leaf (.ver (.hor .leaf (.ver (.hor .leaf (.ver .leaf .leaf)) .leaf)) .leaf))) (.ver .leaf (.hor (.ver (.hor (.ver .leaf (.hor .leaf (.ver .leaf .leaf))) (.ver .leaf (.hor (.ver .leaf .leaf) .leaf))) (.hor .leaf (.ver (.hor .leaf (.ver .leaf .leaf)) .leaf))) (.ver .leaf (.hor (.ver (.hor (.ver .leaf .leaf) (.ver .leaf .leaf)) .leaf) (.ver .leaf (.hor (.ver .leaf .leaf) (.ver .leaf .leaf))))))))) (.ver .leaf (.hor (.ver .leaf (.hor (.ver .leaf (.hor (.ver .leaf (.hor (.ver .leaf .leaf) .leaf)) .leaf)) .leaf)) .leaf))) (.hor .leaf (.ver (.hor (.ver (.hor (.ver (.hor (.ver (.hor .leaf .leaf) .leaf) (.ver (.hor (.ver .leaf .leaf) .leaf) .leaf)) .leaf) (.ver (.hor (.ver .leaf .leaf) (.ver .leaf .leaf)) .leaf)) .leaf) (.ver (.hor (.ver .leaf (.hor (.ver .leaf .leaf) (.ver .leaf .leaf))) (.ver .leaf (.hor (.ver .leaf .leaf) .leaf))) (.hor .leaf (.ver .leaf .leaf)))) .leaf))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem result (u v : ℝ) (hp : u^2 + v^2 + v ≤ 2) : 0 ≤ evalP (u^2) v terms :=
  on_disk (B:=2^101) (m:=5) (n:=4) (t:=lower) (s:=upper)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) u v hp

end RankCompetition.NR01.Flux.Packed.Lam
