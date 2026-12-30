import KSFullChannelFocus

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

open KSSpine (positive negative)

theorem forward : degree (positive X) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i z
    have q := reduce (!i) z (fromR X z i)
    rw [Bool.not_not] at q
    exact q
  · intro p i z
    exact emit i z (enter X z p i)
  · intro p i z
    exact receive 4 5 i (move 4 5 z) (leave X _ p i)
  intro i z
  exact insert i (move 4 5 z) (toR X _ i)

theorem backward : degree (negative X) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i z
    have q := reduce (!i) z (toR X z i)
    rw [Bool.not_not] at q
    exact q
  · intro p i z
    exact emit i z (leaveDual X z p i)
  · intro p i z
    exact receive 5 4 i (move 5 4 z) (enterDual X _ p i)
  intro i z
  exact insert i (move 5 4 z) (fromRdual X _ i)

end
end KSChannel