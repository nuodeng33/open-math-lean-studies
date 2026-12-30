import KSFullThetaDegree
import KSFullThetaMirror

namespace KSSeed
open Complex KSTorus
open scoped Matrix ContDiff
noncomputable section

theorem indexAct (j : Bool) (a : Period) :
    (doubled (mid j)).indices a = (before j).indices (indexLambda a) := by
  apply displacementInjective
  rw [←LatticeMap.preserves,←LatticeMap.preserves,acts,linearLambda]

theorem pullAct (j : Bool) (a : Period) (x : Pair) :
    (doubled (mid j)).pull a x = (before j).pull (indexLambda a) (lambda x) := by
  rw [LatticeMap.pull,LatticeMap.pull,indexAct,acts]

namespace LatticeMap
variable (L : LatticeMap)

def inversion (x : Pair) : R2 := invert (L.matrix x).1

theorem reverseAnalytic : ContDiff ℂ ω (fun x => op (L.inversion x)) := by
  apply contDiff_clm_apply_iff.mpr
  intro u
  apply contDiff_pi.mpr
  intro i
  have q : ContDiff ℂ ω theta := thetaEntire.contDiff
  fin_cases i
  · simp [opEval,inversion,invert,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    exact contDiff_const.add ((q.comp (contDiff_fst.comp L.matrix.contDiff)).mul contDiff_const)
  simp [opEval,inversion,invert,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  exact contDiff_const

theorem reverseTwice (x : Pair) :
    L.inversion (-x) * L.inversion x = 1 := by
  rw [inversion,inversion,map_neg,Prod.fst_neg,involutive]

theorem reversePull (a : Period) (x : Pair) :
    L.inversion (x+displacement a) * L.pull a x = L.pull (-a) (-x) * L.inversion x := by
  rw [inversion,pull,pull,inversion,map_add,L.preserves,map_neg,map_neg,reverseStep]

theorem reverseTwist (a : Period) (x : Pair) :
    (doubled L).inversion (x+displacement a) * L.twist a x =
      L.twist (-a) (-x) * (doubled L).inversion x := by
  have h : L.factor (-a) (-x) = L.factor a x := by
    rw [factor,factor,map_neg,map_neg,reverseFactor]
  rw [twist,twist,h,mul_smul_comm,smul_mul_assoc,reversePull]

end LatticeMap
end
end KSSeed