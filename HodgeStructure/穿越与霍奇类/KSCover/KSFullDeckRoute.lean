import KSFullDeckActive

namespace KSDeck
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSSeed KSLocal KSCov
variable (L : LatticeMap) (v : KSLocal.Chart Slot)

theorem entering (p i : Bool) {F : V → PairFibre} (h : reg F) :
    reg (fun z => (reversing L z).enter v p i (F z)) := by
  cases p <;> cases i
  · exact outer h (reflection _ _)
  · exact outer (const 1) h
  · exact outer (const 1) (mult h (reflection _ _))
  exact outer (mult h (reflection _ _)) (reflection _ _)

theorem leaving (p i : Bool) {F : V → FourFibre} (h : reg F) :
    reg (fun z => (reversing L z).leave v p i (F z)) := by
  cases p <;> cases i
  · exact post h (absorb false)
  · exact post h (absorb true)
  · exact post h (absorb false)
  exact mult (mult (reflection _ _) (post h (absorb true))) (reflection _ _)

theorem starting (i : Bool) : reg (fun z => (reversing L z).start v i 1) := by
  cases i
  · exact const _
  simpa only [Reflection.start,ite_true,LinearMap.toSpanSingleton_apply,one_smul] using reflection L v.w

def via (p i j : Bool) (z : V) := (reversing L z).via v p i j
def source (p i : Bool) (z : V) := (reversing L z).source v p i
def target (p i : Bool) (z : V) := (reversing L z).target v p i

theorem viaReg (p i j : Bool) : reg (via L v p i j) :=
  operator _ fun u => leaving L v p j (entering L v p i (const u))

theorem sourceReg (p i : Bool) : reg (source L v p i) :=
  entering L v p i (starting L v i)

theorem targetReg (p i : Bool) : reg (target L v p i) :=
  operator _ fun u => post (leaving L v p i (const u)) KSKoszul.evaluation

end
end KSDeck