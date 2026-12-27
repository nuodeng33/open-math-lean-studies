import SixthBranchDeepQuotients
import SixthBranchDenominators

/-! Verify all structural and monic-quotient identities for the deeper chart. -/
namespace MF25.ReflectionSixthPacket.Source.Calc.Inner
set_option maxHeartbeats 6500000
set_option maxRecDepth 48000

def plan : Plan := ⟨true,10,Y,T,Pre,V,W,D,Q,U,t0,t1,t2,t3⟩

theorem base : plan.Base :=
  ⟨topY,by decide +kernel,topT,topV,boundT,boundPre,boundV,boundW,first,second,third⟩

theorem slots : plan.Slots := by
  constructor <;> decide +kernel

theorem corrections : plan.Corrections :=
  ⟨topD,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem shift1 : check 10 8 (product 10 U t0) V t1=true := by decide +kernel

theorem shift2 : check 10 8 (product 10 U t1) V t2=true := by decide +kernel

theorem shift3 : check 10 8 (product 10 U t2) V t3=true := by decide +kernel

#print axioms base
#print axioms slots
#print axioms corrections
#print axioms shift1
#print axioms shift2
#print axioms shift3
end MF25.ReflectionSixthPacket.Source.Calc.Inner
