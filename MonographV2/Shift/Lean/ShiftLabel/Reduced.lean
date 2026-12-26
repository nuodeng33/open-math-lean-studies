import ShiftLabel.Reduction16

namespace MultiplicationBudget.Ch3Shift
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 120000

/-- All substitutions use literal ideal identities in the original
commutative rational algebra. In particular no residue-field unit
hypothesis on the two-by-two determinant is needed. -/
theorem reduced_rows {E : Type*} [CommRing E] [Algebra ℚ E] (x : ℕ → E) (h : Vanishing x) :
    evalR 41 x rawResidue0 = 0 ∧
    evalR 41 x step5r10 = 0 ∧
    evalR 41 x step6r3 = 0 ∧
    evalR 41 x step6r7 = 0 := by
  have pivot (a b d q : RP) (ok : secondIdealCheck 41 a b d q = true)
      (ha : evalR 41 x a = 0) (hd : evalR 41 x d = 0) : evalR 41 x b = 0 :=
    (secondIdealCheck_preserve 41 x a b d q ok hd).symm.trans ha
  have h_step0r3 := pivot rawResidue3 step0r3 rawResidue2 step0r3q check_step0r3 h.h3 h.h2
  have h_step0r4 := pivot rawResidue4 step0r4 rawResidue2 step0r4q check_step0r4 h.h4 h.h2
  have h_step0r6 := pivot rawResidue6 step0r6 rawResidue2 step0r6q check_step0r6 h.h6 h.h2
  have h_step0r7 := pivot rawResidue7 step0r7 rawResidue2 step0r7q check_step0r7 h.h7 h.h2
  have h_step0r9 := pivot rawResidue9 step0r9 rawResidue2 step0r9q check_step0r9 h.h9 h.h2
  have h_step0r10 := pivot rawResidue10 step0r10 rawResidue2 step0r10q check_step0r10 h.h10 h.h2
  have h_step1r7 := pivot step0r7 step1r7 step0r4 step1r7q check_step1r7 h_step0r7 h_step0r4
  have h_step2r7 := pivot step1r7 step2r7 step0r9 step2r7q check_step2r7 h_step1r7 h_step0r9
  have h_step3r7 := pivot step2r7 step3r7 step0r6 step3r7q check_step3r7 h_step2r7 h_step0r6
  have h_step4r7 := pivot step3r7 step4r7 rawResidue5 step4r7q check_step4r7 h_step3r7 h.h5
  have h_step5r1 := pivot rawResidue1 step5r1 rawResidue8 step5r1q check_step5r1 h.h1 h.h8
  have h_step5r3 := pivot step0r3 step5r3 rawResidue8 step5r3q check_step5r3 h_step0r3 h.h8
  have h_step5r7 := pivot step4r7 step5r7 rawResidue8 step5r7q check_step5r7 h_step4r7 h.h8
  have h_step5r10 := pivot step0r10 step5r10 rawResidue8 step5r10q check_step5r10 h_step0r10 h.h8
  have h_step6r3 := pivot step5r3 step6r3 step5r1 step6r3q check_step6r3 h_step5r3 h_step5r1
  have h_step6r7 := pivot step5r7 step6r7 step5r1 step6r7q check_step6r7 h_step5r7 h_step5r1
  exact ⟨h.h0, h_step5r10, h_step6r3, h_step6r7⟩

#print axioms reduced_rows

end
end MultiplicationBudget.Ch3Shift
