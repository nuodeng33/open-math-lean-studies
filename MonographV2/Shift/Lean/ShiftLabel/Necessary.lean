import ShiftLabel.Cross
import ShiftLabel.Group0
import ShiftLabel.Group10
import ShiftLabel.Group3
import ShiftLabel.Group7

namespace MultiplicationBudget.Ch3Shift
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 120000

theorem row_root {E : Type*} [CommRing E] [Algebra ℚ E] (x : ℕ → E) (h : Vanishing x) :
    (cross (cv x)).eval (x 5) = 0 := by
  obtain ⟨h0,h10,h3,h7⟩ := reduced_rows x h
  rw [grouped0] at h0
  rw [grouped10] at h10
  rw [grouped3] at h3
  rw [grouped7] at h7
  exact cross_vanishes (cv x) (x 0) (x 8) (x 5) (x 6) h0 h10 h3 h7

#print axioms row_root

end
end MultiplicationBudget.Ch3Shift
