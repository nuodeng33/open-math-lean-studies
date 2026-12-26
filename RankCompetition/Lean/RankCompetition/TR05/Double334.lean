module

public import RankCompetition.TR05.DoubleBase

/-!
Simultaneous mixed columns for 3 × 3 × 4 at 2 pairs.
Coordinates and speeds are explicit natural numbers.
-/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.TR05.Radix.Doubles.Double334

private def sites : Positions 7 2 := ![
  ![2,3,1,4,4,2,1],
  ![1,1,4,3,1,2,3]]

private def speeds : Positions 7 2 := ![
  ![2,1,0,2,1,0,2],
  ![2,1,1,2,2,2,0]]

private def masks : List (List (Fin 7)) := [
  [],
  [0],
  [1],
  [2],
  [3],
  [2,4],
  [2,5],
  [2,6],
  [0,4],
  [1,4],
  [3,6],
  [4],
  [0,6],
  [0,5],
  [0,3],
  [0,2],
  [0,2,4],
  [1,6],
  [0,3,4],
  [0,3,6],
  [6],
  [0,2,5],
  [0,2,6],
  [0,3,5],
  [1,5],
  [3,4],
  [5],
  [3,5],
  [1,2],
  [1,2,4]]

private def labels : Fin 7 → Fin 3 := ![0,0,1,1,2,2,2]

private def weights : List ℕ := [
  514517170366101437598,
  540854601263217386893,
  118979641303384488371,
  647817596881128762305,
  849460638021046127464,
  67775308390164565062,
  32794952506103579646,
  434106797334053397608,
  802263313594406343536,
  519402850962234393534,
  21216743811172014626,
  814494312585071967298,
  168567278850373607221,
  31305313164062548638,
  842594724310381161971,
  642123474661059187558,
  306943850529796141449,
  510640034772969140857,
  774396556037114707860,
  595734318793232027953,
  766636694389829188114,
  483747183806229277292,
  661506893884634741941,
  257503848947915450211,
  689275205620345428406,
  678617895118636460735,
  232183795863198653955,
  122551698299654209907,
  903312939696188581323,
  513934090052213454701]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
theorem rank : Ready [3,3,4] 2 :=
  ready (l:=[3,3,4]) (π:=labels) (x:=sites) (u:=speeds) (rows:=masks) (cert:=weights)
    (b:=17) (p:=5) (M:=4095) (by decide +kernel) (by decide +kernel)

end RankCompetition.TR05.Radix.Doubles.Double334
