import KSFullStalkSplit

namespace KSStalk
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSLocal
variable (L : KSSeed.LatticeMap) (z : KSDeck.V) (p i : Bool)

theorem enterNonzero : KSArrow.enter L 4 p i z ≠ 0 := by
  let T := KSDeck.reversing L z
  let v := KSDeck.slots 4
  have h : Function.Injective (T.enter v p i) := Function.LeftInverse.injective (leftInverse T v p i)
  intro u
  apply (one_ne_zero (α:=KSDeck.PairFibre))
  exact h (by change KSArrow.enter L 4 p i z 1 = KSArrow.enter L 4 p i z 0; rw [u]; rfl)

theorem leaveNonzero : KSArrow.leave L 5 p i z ≠ 0 := by
  let T := KSDeck.reversing L z
  let v := KSDeck.slots 5
  have h : KSArrow.leave L 5 p i z (extend T v p i 1) = 1 := rightInverse T v p i 1
  intro u
  rw [u,LinearMap.zero_apply] at h
  exact one_ne_zero h.symm

theorem startNonzero : KSArrow.start L i z ≠ 0 := by
  cases i
  · change (1:ℂ) • (1:KSDeck.PairFibre) ≠ 0
    rw [one_smul]
    exact one_ne_zero
  let T := KSDeck.reversing L z
  let v := KSDeck.slots 4
  change (1:ℂ) • T.θ v.w ≠ 0
  rw [one_smul]
  intro h
  have u := T.coherence v.w
  rw [h,zero_mul] at u
  exact one_ne_zero u.symm

theorem finishNonzero : KSArrow.finish z ≠ 0 := by
  intro h
  have a : KSLocal.last (1:KSDeck.PairFibre) = 0 := DFunLike.congr_fun h 1
  norm_num [KSLocal.last,Fin.sum_univ_two] at a

end
end KSStalk