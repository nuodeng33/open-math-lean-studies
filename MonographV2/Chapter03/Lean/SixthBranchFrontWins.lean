import SixthBranchFrontAcceptance
import SixthBranchExpected

/-! The eleven literal comparisons through the first orders. -/
namespace MF25.ReflectionSixthPacket.Source.Calc.Outer
open RatJet.Sixth RatJet.Sixth.Solution Lift.Poly Lift.Poly.Weighted
set_option maxHeartbeats 8000000
set_option maxRecDepth 48000

theorem quotients : plan.Quotients :=
  ⟨boundD,boundQ,boundU,boundt0,boundt1,boundt2,boundt3,fourth,start,shift1,shift2,shift3⟩

theorem validated : plan.Sound := ⟨base,slots,corrections,quotients⟩

theorem result0 : wins plan 0 (order 0) (First.table.row 0)=true := by decide +kernel

theorem result1 : wins plan 1 (order 1) (First.table.row 1)=true := by decide +kernel

theorem result2 : wins plan 2 (order 2) (First.table.row 2)=true := by decide +kernel

theorem result3 : wins plan 3 (order 3) (First.table.row 3)=true := by decide +kernel

theorem result4 : wins plan 4 (order 4) (First.table.row 4)=true := by decide +kernel

theorem result5 : wins plan 5 (order 5) (First.table.row 5)=true := by decide +kernel

theorem result6 : wins plan 6 (order 6) (First.table.row 6)=true := by decide +kernel

theorem result7 : wins plan 7 (order 7) (First.table.row 7)=true := by decide +kernel

theorem result8 : wins plan 8 (order 8) (First.table.row 8)=true := by decide +kernel

theorem result9 : wins plan 9 (order 9) (First.table.row 9)=true := by decide +kernel

theorem result10 : wins plan 10 (order 10) (First.table.row 10)=true := by decide +kernel

theorem verified (i : Fin 11) : wins plan i (order i) (First.table.row i)=true := by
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
end MF25.ReflectionSixthPacket.Source.Calc.Outer
