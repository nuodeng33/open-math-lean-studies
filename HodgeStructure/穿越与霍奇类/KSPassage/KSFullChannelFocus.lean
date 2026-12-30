import KSFullChannelArrows

namespace KSChannel
open KSWeighted KSSlot KSRidge
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (Γ V)
open KSAssembly (initial entry turnedA turnedB turnedC)
open KSPlane (reset)
open KSRecode (focused)
open KSSingle (move)
variable {L : KSSeed.LatticeMap} (X : KSSingle.Twelve L)

variable (z : V) (p i : Bool) (m : Γ)

theorem fromR : focused (initial X z i m) :=
  (KSShift.physical _ 4 4 (!i) (!i) rfl (X.fromR i) m (reset m z)).1

theorem toR : focused (KSAssembly.final X z i m) :=
  (KSShift.physical _ 5 5 (!i) (!i) rfl (X.toR i) m (reset m z)).1

theorem enter : focused (entry X z 4 i p i m) :=
  (KSShift.physical _ 4 4 i i rfl (X.enter p i) m (reset m z)).1

theorem leave : focused (KSAssembly.exit X z 5 i p i m) :=
  (KSShift.physical _ 5 5 i i rfl (X.leave p i) m (reset m z)).1

theorem fromRdual : focused (turnedA X z i m) :=
  KSRecode.post _ (Module.Dual.eval ℂ KSDeck.PairFibre) (fromR X z i m)

theorem enterDual : focused (turnedB X z 4 i p i m) :=
  KSRecode.post _ Module.Dual.transpose (enter X z p i m)

theorem leaveDual : focused (turnedC X z 5 i p i m) :=
  KSRecode.post _ Module.Dual.transpose (leave X z p i m)

end
end KSChannel