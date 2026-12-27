import FirstPeakSeven
import FirstPeakIdentity

/-! In the monomial limit, the seven projected rows alone force the
fifth remainder to vanish, over every characteristic-zero field. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Small
open Polynomial OrderedB BRowBridge
open MF25.ReflectionSixthPacket MF25.ReflectionSixthPacket.Source.Calc
open MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.GeometricMass.Peak.Integer
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 46000

theorem lift11 : scaleRat 81 low11=Integer.rat r11 := by decide +kernel
theorem lift10 : scaleRat 81 low10=Integer.rat r10 := by decide +kernel
theorem lift9 : scaleRat 81 low9=Integer.rat r9 := by decide +kernel
theorem lift7 : scaleRat 81 low7=Integer.rat r7 := by decide +kernel
theorem lift6 : scaleRat 81 low6=Integer.rat r6 := by decide +kernel
theorem lift5 : scaleRat 81 low5=Integer.rat r5 := by decide +kernel
theorem lift3 : scaleRat 81 low3=Integer.rat r3 := by decide +kernel

variable {K : Type} [Field K] [CharZero K]

theorem no_fifth (x : ℕ → K) (hx : x 0^(0+1)=0) (e : Rest (data x)) : x 7=0 := by
  by_contra hg
  obtain ⟨h11,h10,h9,h7,h6,h5,h3⟩ := row_values x hx e
  apply excluded x hg
  intro b hb
  simp only [bundle,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨safe11.1,safe11.2,vanishing x lift11 h11⟩
  · exact ⟨safe10.1,safe10.2,vanishing x lift10 h10⟩
  · exact ⟨safe9.1,safe9.2,vanishing x lift9 h9⟩
  · exact ⟨safe7.1,safe7.2,vanishing x lift7 h7⟩
  · exact ⟨safe6.1,safe6.2,vanishing x lift6 h6⟩
  · exact ⟨safe5.1,safe5.2,vanishing x lift5 h5⟩
  · exact ⟨safe3.1,safe3.2,vanishing x lift3 h3⟩

#print axioms no_fifth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Small
