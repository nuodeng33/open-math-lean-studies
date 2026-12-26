module

public import RankCompetition.TR05.Ranked

/-!
Checked high rows for 2 × 2 × 2 × 2 through rank 3.
Generator parameters: seed 1, maximum 5.
-/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.TR05.Radix.Seed2_2_2_2_3

private def sites : Positions 4 1 := ![
  ![2,5,1,3]]

private def masks : List (List (Fin 4)) := [
  [2,3],
  [1,3],
  [1,2],
  [1,2,3],
  [0,3],
  [0,2],
  [0,2,3],
  [0,1],
  [0,1,3]]

private def labels : Fin 4 → Fin 4 := ![0,1,2,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private noncomputable def weights : List ProofRow := [
  ⟨720, [0,0,480,176,840,150,0,0,27],
   [630,210,0,0,0,0,575,270,0]⟩,
  ⟨720, [0,0,1920,0,1560,0,0,0,153],
   [1170,390,0,16,0,750,725,810,0]⟩,
  ⟨240, [90,30,0,0,0,150,25,0,19],
   [0,0,0,48,120,0,0,30,0]⟩,
  ⟨720, [270,0,480,176,840,0,0,0,57],
   [0,390,0,0,0,750,725,90,0]⟩,
  ⟨1080, [450,390,0,0,0,390,665,450,0],
   [0,0,840,128,840,0,0,0,141]⟩,
  ⟨1080, [0,0,240,16,240,0,0,0,57],
   [90,150,0,0,0,150,145,90,0]⟩,
  ⟨1080, [0,0,240,88,240,0,0,0,57],
   [90,150,0,0,0,150,325,90,0]⟩,
  ⟨1080, [0,0,240,88,240,0,0,0,21],
   [90,150,0,0,0,150,145,90,0]⟩,
  ⟨360, [0,0,120,8,120,0,0,0,21],
   [90,30,0,0,0,30,65,90,0]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem rank : Ranked ![2,2,2,2] 1 :=
  ranked (B:=131072) (π:=labels) (x:=sites) (rows:=masks) (cert:=weights)
    (by decide +kernel) (by decide +kernel)

end RankCompetition.TR05.Radix.Seed2_2_2_2_3
