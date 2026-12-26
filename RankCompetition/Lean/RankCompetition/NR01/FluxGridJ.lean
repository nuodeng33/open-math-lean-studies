module

public import RankCompetition.NR01.FluxTree

/-! Exact sign test for the J polynomial, with denominators cleared. -/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.NR01.Flux.Packed.J

def terms : Terms := [
  ⟨-4622943,1,5⟩,
  ⟨-4177700,2,4⟩,
  ⟨-3621796,1,6⟩,
  ⟨-2414409,3,2⟩,
  ⟨-1853198,1,0⟩,
  ⟨-1294223,2,3⟩,
  ⟨-841702,0,7⟩,
  ⟨-780691,0,8⟩,
  ⟨-761057,4,0⟩,
  ⟨185953,0,1⟩,
  ⟨533082,0,0⟩,
  ⟨1344414,0,2⟩,
  ⟨1646294,3,1⟩,
  ⟨1827118,0,3⟩,
  ⟨1956624,0,4⟩,
  ⟨2739233,1,1⟩,
  ⟨3097197,2,0⟩,
  ⟨3804551,0,5⟩,
  ⟨4640081,0,6⟩,
  ⟨5308007,3,0⟩,
  ⟨6541541,2,1⟩,
  ⟨7550150,1,2⟩,
  ⟨13350712,1,3⟩,
  ⟨13541197,1,4⟩,
  ⟨16006259,2,2⟩]

private noncomputable def lower : Tree := .leaf
private noncomputable def upper : Tree := (.hor (.ver (.hor .leaf .leaf) .leaf) .leaf)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem result (u v : ℝ) (hp : u^2 + v^2 + v ≤ 2) : 0 ≤ evalP (u^2) v terms :=
  on_disk (B:=2^66) (m:=9) (n:=8) (t:=lower) (s:=upper)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) u v hp

end RankCompetition.NR01.Flux.Packed.J
