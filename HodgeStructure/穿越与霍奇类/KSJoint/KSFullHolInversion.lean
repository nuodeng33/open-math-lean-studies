import KSFullGermLocal
import KSFullThetaAll

namespace KSHol
open KSSeed KSTorus Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

variable (L : LatticeMap)

/-- In the source frame z and the target frame -z+displacement a. -/
def lift (a : Period) (z : Pair) := L.pull a (-z) * L.inversion z

theorem reflect (a : Period) (x y : Pair) (h : displacement a = x+y) :
    lift L a y * lift L a x = 1 := by
  have r : y = -x+displacement a := by rw [h];abel
  have m := L.reversePull a (-x)
  rw [←r,neg_neg] at m
  have q : displacement (-a) = -displacement a := by
    rw [eq_neg_iff_add_eq_zero,←displace,neg_add_cancel]
    simp [displacement]
  have k := L.pullPlus a (-a) x
  rw [q,h,show x+-(x+y) = -y by abel,add_neg_cancel,L.pullZero] at k
  rw [lift,lift,Matrix.mul_assoc,←Matrix.mul_assoc (L.inversion y),m,
      Matrix.mul_assoc,L.reverseTwice,mul_one]
  exact k.symm

theorem changing (a b c : Period) (x : Pair) :
    L.pull b (-x+displacement c) *
      lift L a (x+displacement (-c+a)) *
      L.pull (-c+a) x = lift L (b+c) x := by
  have r := L.reversePull (-c+a) x
  have d : displacement (-(-c+a)) = -displacement (-c+a) := by
    rw [eq_neg_iff_add_eq_zero,←displace,neg_add_cancel]
    simp [displacement]
  have q := L.pullPlus a (-(-c+a)) (-x)
  rw [d,show -x + -displacement (-c+a) = -(x+displacement (-c+a)) by abel,
    show a+ -(-c+a) = c by abel] at q
  rw [lift,lift,Matrix.mul_assoc,Matrix.mul_assoc,r,←Matrix.mul_assoc (L.pull a _),
       ←q,←Matrix.mul_assoc,←L.pullPlus]

theorem replace (a b c : Period) (x : Pair) :
    L.pull b (-(x+displacement c)+displacement a) * lift L a (x+displacement c) *
      L.pull c x = lift L (b+a-c) x := by
  have e : displacement (a-c) = displacement a - displacement c := by
    rw [eq_sub_iff_add_eq,←displace,sub_add_cancel]
  have q := changing L a b (a-c) x
  rw [e,show -(a-c)+a=c by abel,show -x+(displacement a-displacement c)=
    -(x+displacement c)+displacement a by abel,←add_sub_assoc] at q
  exact q

theorem liftAnalytic (a : Period) : ContDiff ℂ ω (fun z => op (lift L a z)) := by
  have k : ContDiff ℂ ω (fun z => op (L.pull a (-z))) :=
    (stepAnalytic _).comp (L.matrix.contDiff.comp contDiff_id.neg)
  simp only [lift,opMult]
  exact k.clm_comp L.reverseAnalytic

end
end KSHol