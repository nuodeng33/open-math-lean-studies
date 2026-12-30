import KSFullReframeLift

namespace KSReframe
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSSeed KSLocal KSCov
open KSDeck (Key Slot V Γ)

variable {T W : Type} [AddCommGroup T] [AddCommGroup W]
  (f : T →+ W) (U : Reflection W (Fin 2) ℂ) (v : KSLocal.Chart T)

def send : KSLocal.Chart W := ⟨f v.x,f v.w,f v.a,f v.b⟩

theorem vector : KSPatch.vector (send f v) = f ∘ KSPatch.vector v := by
  funext i
  fin_cases i <;> rfl

theorem enters (p i : Bool) :
    (restriction f U).enter v p i = U.enter (send f v) p i := by
  cases p <;> cases i <;>
    simp [Reflection.enter,restriction,send,KSLocal.Chart.d]

theorem leaves (p i : Bool) :
    (restriction f U).leave v p i = U.leave (send f v) p i := by
  cases p <;> cases i <;> simp [Reflection.leave,restriction,send]

theorem starts (i : Bool) : (restriction f U).start v i = U.start (send f v) i := by
  cases i <;> rfl

theorem via (p i j : Bool) :
    (restriction f U).via v p i j = U.via (send f v) p i j := by
  rw [Reflection.via,Reflection.via,leaves,enters]

theorem launch (p i : Bool) :
    (restriction f U).source v p i = U.source (send f v) p i := by
  rw [Reflection.source,Reflection.source,enters,starts]

theorem arrive (p i : Bool) :
    (restriction f U).target v p i = U.target (send f v) p i := by
  rw [Reflection.target,Reflection.target,leaves]

end
end KSReframe