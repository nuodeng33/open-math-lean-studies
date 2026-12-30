import KSFullDeckRestriction

namespace KSDeck
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSSeed KSLocal

variable (L : LatticeMap)

theorem viaNZ (i j : Bool) :
    via L (slots (Reflection.which i j)) false i j 0 ≠ 0 := by
  have p := (reversal L).unitVia (compare (slots (Reflection.which i j)) 0 0)
    i j (lies _ _ planeZero) 0
  have q : via L (slots (Reflection.which i j)) false i j 0 1 ≠ 0 := by
    cases i <;> cases j <;> exact p
  exact fun h => q (by rw [h];rfl)

theorem targetNZ (p : Bool) : target L (slots 5) p false 0 ≠ 0 := by
  intro h
  have e := DFunLike.congr_fun h (KSLocal.outer (1:PairFibre) 1)
  rw [target,Reflection.targetFormula,capLeft,one_mul] at e
  norm_num [last,Fin.sum_univ_two] at e

theorem middleGlobal (i j : Bool) :
    let v := slots (Reflection.which i j)
    (between L v i j).data.equal (via L v false i j) (via L v true i j) := by
  intro v
  exact Data.fromPlane _ _ _ (viaReg _ _ _ _ _) (viaReg _ _ _ _ _) (viaEq L i j)
    (viaNZ L i j) (System.descends _ _ (viaFixed L false i j))

theorem sourceGlobal (p : Bool) :
    (ambient L (slots 4) p).data.equal (source L (slots 4) p false)
      (source L (slots 4) p true) :=
  Data.fromPlane _ _ _ (sourceReg _ _ _ _) (sourceReg _ _ _ _) (sourceEq L p)
    ((reversing L 0).unitSource _ p 0) (System.descends _ _ (sourceFixed L p false))

theorem targetGlobal (p : Bool) :
    (pairing L (slots 5) p).data.equal (target L (slots 5) p false)
      (target L (slots 5) p true) :=
  Data.fromPlane _ _ _ (targetReg _ _ _ _) (targetReg _ _ _ _) (targetEq L p)
    (targetNZ L p) (System.descends _ _ (targetFixed L p false))

end
end KSDeck