import BReflection.TenthGCornerPin
import BReflection.TenthGConsumeSys158
import BReflection.TenthGConsumeSys162
namespace MultiplicationBudget.BReflection.TenthG
open MultiplicationBudget.BReflection.Ninth (evalTerms chartVal)
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000

theorem pin_g030 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (ha : z 0=1) (hr : z 3=1) (hu : z 6=0) (hz9 : z 9=0)
    (hz : ∀ j,evalTerms (chartTerms ⟨true,false⟩ j) z=0) : ∀ i : Fin 10,i≠0→ i≠3→ z i=0 := by
  have hd : z 1=0 := by by_contra h; exact reject_a158 z ha hr hu hz9 h hz
  have hx : z 4=0 := by by_contra h; exact reject_a162 z ha hr hu hz9 h hz
  obtain ⟨hh,ht,hc,hs⟩:=corner_g030_four_zero z ha hd hr hx hu hz9 hz
  intro i h0 h3
  fin_cases i <;> first | exact False.elim (h0 rfl) | exact hd | exact hh | exact False.elim (h3 rfl) | exact hx | exact ht | exact hu | exact hc | exact hs | exact hz9
#print axioms pin_g030
end
end MultiplicationBudget.BReflection.TenthG
