import KSFullDeckRoute

namespace KSDeck
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSSeed KSLocal

variable (L : LatticeMap)

theorem viaFixed (p i j : Bool) (a : Γ) (z : V) (h : plane z) :
    let v := slots (Reflection.which i j)
    (between L v i j).U a z (via L v p i j z) = via L v p i j (shift a z) := by
  intro v
  rw [mixed,via,via,←replaced]
  have e := KSCov.via (reversal L) (step L) (compare v a z) p i j (lies _ _ h)
  cases p <;> cases i <;> cases j <;> exact e

theorem sourceFixed (p i : Bool) (a : Γ) (z : V) (h : plane z) :
    (ambient L (slots 4) p).U a z (source L (slots 4) p i z) =
      source L (slots 4) p i (shift a z) := by
  rw [active,source,source,←replaced]
  have e := KSCov.source (reversal L) (step L) (compare (slots 4) a z) p i (lies _ _ h)
  cases p <;> cases i <;> exact e

theorem targetFixed (p i : Bool) (a : Γ) (z : V) (h : plane z) :
    (pairing L (slots 5) p).U a z (target L (slots 5) p i z) =
      target L (slots 5) p i (shift a z) := by
  rw [final,target,target,←replaced]
  have e := KSCov.out (reversal L) (step L) (compare (slots 5) a z) p i (lies _ _ h)
  cases p <;> cases i <;> exact e

theorem viaEq (i j : Bool) :
    let v := slots (Reflection.which i j)
    Data.along (via L v false i j) (via L v true i j) := by
  intro v z h
  have e := (reversal L).agree (compare v 0 z) i j (lies _ _ h)
  cases i <;> cases j <;> exact e

theorem sourceEq (p : Bool) :
    Data.along (source L (slots 4) p false) (source L (slots 4) p true) := by
  intro z h
  have e := (reversal L).sourceEq (compare (slots 4) 0 z) p (lies _ _ h)
  cases p <;> exact e

theorem targetEq (p : Bool) :
    Data.along (target L (slots 5) p false) (target L (slots 5) p true) := by
  intro z h
  have e := (reversal L).targetEq (compare (slots 5) 0 z) p (lies _ _ h)
  cases p <;> exact e

end
end KSDeck