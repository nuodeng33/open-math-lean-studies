import SixthRatJetSound

namespace MF25.ReflectionSixthPacket.RatJet
noncomputable section
variable {A:Type*} [CommRing A] [Algebra ℚ A]
set_option maxHeartbeats 300000

/-- Check a literal ideal identity using only the already proved sparse
rational evaluator. No trust in external FLINT substitutions is required.
The bound 10 is ample for the original chart graph (actual max exponent 6). -/
def secondIdealCheck (n:ℕ) (old new divisor quotient:RP) : Bool :=
  expsLeR n 10 divisor && expsLeR n 10 quotient &&
    decide (mergeRat old (negRat new)=mulRat divisor quotient)

theorem secondIdealCheck_sound (n:ℕ) (x:ℕ→A) (old new divisor quotient:RP)
    (h:secondIdealCheck n old new divisor quotient=true):
    evalR n x old-evalR n x new=evalR n x divisor*evalR n x quotient:=by
  simp only [secondIdealCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hd,hq⟩,he⟩:=h
  rw [sub_eq_add_neg,←evalR_neg,←evalR_merge,he,
    evalR_mul n x (d1:=10) (d2:=10) (by decide) _ _ hd hq]

/-- At actual points on the selected pivot equation, the ideal identity
preserves the value of the row exactly. -/
theorem secondIdealCheck_preserve (n:ℕ) (x:ℕ→A) (old new divisor quotient:RP)
    (h:secondIdealCheck n old new divisor quotient=true)
    (hz:evalR n x divisor=0):evalR n x old=evalR n x new:=by
  have hs:=secondIdealCheck_sound n x old new divisor quotient h
  rw [hz,zero_mul] at hs
  exact sub_eq_zero.mp hs

#print axioms secondIdealCheck_sound
#print axioms secondIdealCheck_preserve
end
end MF25.ReflectionSixthPacket.RatJet
