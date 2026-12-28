import OrbitHistoryMeanB
import OrbitHistoryFullB
import OrbitHistoryGapS
import OrbitHistoryRemainderS
import OrbitHistoryShift20
import OrbitHistoryMissing20
import OrbitHistoryBlock2
import OrbitHistoryBlock1
import OrbitHistoryWhole32

/-! The printed minors for the monic affine-orbit charts, with signs retained. -/
namespace MF25.FullOrbit.History

theorem printed_determinants :
    MeanB.source.det = -6 ∧ FullB.source.det = -228851587177512960 ∧
    GapS.source.det = 1 ∧ RemainderS.source.det = -12 ∧
    Shift20.source.det = -378880 ∧ Missing20.source.det = 0 ∧
    Block1.source.det = -2 ∧ Block2.source.det = 2 ∧ Whole32.source.det = -8 :=
  ⟨MeanB.determinant,FullB.determinant,GapS.determinant,RemainderS.determinant,
    Shift20.determinant,Missing20.determinant,Block1.determinant,Block2.determinant,
    Whole32.determinant⟩

#print axioms printed_determinants
end MF25.FullOrbit.History
