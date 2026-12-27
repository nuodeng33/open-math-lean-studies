import SixthBranchDeepAcceptance
import SixthBranchExpected

/-! The eleven literal comparisons through the deep orders. -/
namespace MF25.ReflectionSixthPacket.Source.Calc.Inner
open RatJet.Sixth RatJet.Sixth.Solution Lift.Poly Lift.Poly.Weighted
set_option maxHeartbeats 8000000
set_option maxRecDepth 48000

theorem quotients : plan.Quotients :=
  ⟨boundD,boundQ,boundU,boundt0,boundt1,boundt2,boundt3,fourth,start,shift1,shift2,shift3⟩

theorem validated : plan.Sound := ⟨base,slots,corrections,quotients⟩

theorem result0 : wins plan 0 (deepOrder 0) (Deep.table.row 0)=true := by decide +kernel

theorem result1 : wins plan 1 (deepOrder 1) (Deep.table.row 1)=true := by decide +kernel

theorem result2 : wins plan 2 (deepOrder 2) (Deep.table.row 2)=true := by decide +kernel

theorem result3 : wins plan 3 (deepOrder 3) (Deep.table.row 3)=true := by decide +kernel

theorem result4 : wins plan 4 (deepOrder 4) (Deep.table.row 4)=true := by decide +kernel

theorem result5 : wins plan 5 (deepOrder 5) (Deep.table.row 5)=true := by decide +kernel

theorem result6 : wins plan 6 (deepOrder 6) (Deep.table.row 6)=true := by decide +kernel

theorem result7 : wins plan 7 (deepOrder 7) (Deep.table.row 7)=true := by decide +kernel

theorem result8 : wins plan 8 (deepOrder 8) (Deep.table.row 8)=true := by decide +kernel

theorem result9 : wins plan 9 (deepOrder 9) (Deep.table.row 9)=true := by decide +kernel

theorem result10 : wins plan 10 (deepOrder 10) (Deep.table.row 10)=true := by decide +kernel

theorem verified (i : Fin 11) : wins plan i (deepOrder i) (Deep.table.row i)=true := by
  fin_cases i
  · exact result0
  · exact result1
  · exact result2
  · exact result3
  · exact result4
  · exact result5
  · exact result6
  · exact result7
  · exact result8
  · exact result9
  · exact result10

#print axioms quotients
#print axioms validated
#print axioms result0
#print axioms result1
#print axioms result2
#print axioms result3
#print axioms result4
#print axioms result5
#print axioms result6
#print axioms result7
#print axioms result8
#print axioms result9
#print axioms result10
#print axioms verified
end MF25.ReflectionSixthPacket.Source.Calc.Inner
