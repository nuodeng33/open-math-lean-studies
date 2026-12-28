module
public import Blocks421Case00
public import Blocks421Case01
public import Blocks421Case02
public import Blocks421Case03
public import Blocks421Case04
public import Blocks421Case05
public import Blocks421Case06
public import Blocks421Case10
public import Blocks421Case11
public import Blocks421Case12
public import Blocks421Case13
public import Blocks421Case14
public import Blocks421Case15
public import Blocks421Case16
public import Blocks421Case20
public import Blocks421Case21
public import Blocks421Case22
public import Blocks421Case23
public import Blocks421Case24
public import Blocks421Case25
public import Blocks421Case26

/-! Exact inverse matrices for each of the three scale residues at all seven sites. -/
@[expose] public section
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace
set_option maxHeartbeats 4000000
set_option maxRecDepth 14000

theorem blocks_inverse (i : Fin 3) (j : Fin 7) : B i j * C i j = 1 := by
  fin_cases i <;> fin_cases j
  · exact BlockProof.inverse00
  · exact BlockProof.inverse01
  · exact BlockProof.inverse02
  · exact BlockProof.inverse03
  · exact BlockProof.inverse04
  · exact BlockProof.inverse05
  · exact BlockProof.inverse06
  · exact BlockProof.inverse10
  · exact BlockProof.inverse11
  · exact BlockProof.inverse12
  · exact BlockProof.inverse13
  · exact BlockProof.inverse14
  · exact BlockProof.inverse15
  · exact BlockProof.inverse16
  · exact BlockProof.inverse20
  · exact BlockProof.inverse21
  · exact BlockProof.inverse22
  · exact BlockProof.inverse23
  · exact BlockProof.inverse24
  · exact BlockProof.inverse25
  · exact BlockProof.inverse26

#print axioms blocks_inverse
end StructureCompetition.Physical45.CompensationRoots.SevenPlace
