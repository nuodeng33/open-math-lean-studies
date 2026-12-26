import FirstRank.ParamDefs

namespace MultiplicationBudget.BReflection.FirstRank
open Matrix
noncomputable section
set_option maxHeartbeats 230000
set_option maxRecDepth 8000


variable {R : Type} [CommRing R]
variable {E : Type} [Field E] [CharZero E]

lemma scaled_slot0 (z : Point R) (u t : R) :
    parameters (weighted z t) (u*t) 0 = parameters z u 0 * t^2 := by
  change z.B*t^2-(2*(u*t)^2) = (z.B-(2*u^2))*t^2
  ring

lemma scaled_slot1 (z : Point R) (u t : R) :
    parameters (weighted z t) (u*t) 1 = parameters z u 1 * t^3 := by
  change z.C1*t^3-(3*(u*t)^3) = (z.C1-(3*u^3))*t^3
  ring

lemma scaled_slot2 (z : Point R) (u t : R) :
    parameters (weighted z t) (u*t) 2 = parameters z u 2 * t^4 := by
  change z.C0*t^4-(5*(u*t)^4) = (z.C0-(5*u^4))*t^4
  ring

lemma scaled_slot3 (z : Point R) (u t : R) :
    parameters (weighted z t) (u*t) 3 = parameters z u 3 * t^2 := by
  change z.M*t^2-((z.K*t^1)^2 + 7*(u*t)^2) = (z.M-(z.K^2 + 7*u^2))*t^2
  ring

lemma scaled_slot4 (z : Point R) (u t : R) :
    parameters (weighted z t) (u*t) 4 = parameters z u 4 * t^3 := by
  change z.N*t^3-((z.A*t^1)^3 + (z.K*t^1)^3 + 11*(u*t)^3) = (z.N-(z.A^3 + z.K^3 + 11*u^3))*t^3
  ring

lemma scaled_slot5 (z : Point R) (u t : R) :
    parameters (weighted z t) (u*t) 5 = parameters z u 5 * t^4 := by
  change z.I*t^4-(13*(u*t)^4) = (z.I-(13*u^4))*t^4
  ring

lemma scaled_slot6 (z : Point R) (u t : R) :
    parameters (weighted z t) (u*t) 6 = parameters z u 6 * t^5 := by
  change z.J*t^5-(17*(u*t)^5) = (z.J-(17*u^5))*t^5
  ring

lemma scaled_slot7 (z : Point R) (u t : R) :
    parameters (weighted z t) (u*t) 7 = parameters z u 7 * t^6 := by
  change z.L*t^6-((z.K*t^1)^6 + 19*(u*t)^6) = (z.L-(z.K^6 + 19*u^6))*t^6
  ring

lemma scaled_slot8 (z : Point R) (u t : R) :
    parameters (weighted z t) (u*t) 8 = parameters z u 8 * t^2 := by
  change z.a*t^2-((z.K*t^1)^2 + 23*(u*t)^2) = (z.a-(z.K^2 + 23*u^2))*t^2
  ring

lemma scaled_slot9 (z : Point R) (u t : R) :
    parameters (weighted z t) (u*t) 9 = parameters z u 9 * t^4 := by
  change z.p*t^4-((z.A*t^1)^4 + 29*(u*t)^4) = (z.p-(z.A^4 + 29*u^4))*t^4
  ring

lemma scaled_slot10 (z : Point R) (u t : R) :
    parameters (weighted z t) (u*t) 10 = parameters z u 10 * t^2 := by
  change z.y*t^2-(31*(u*t)^2) = (z.y-(31*u^2))*t^2
  ring

lemma scaled_slot11 (z : Point R) (u t : R) :
    parameters (weighted z t) (u*t) 11 = parameters z u 11 * t^4 := by
  change z.f*t^4-(37*(u*t)^4) = (z.f-(37*u^4))*t^4
  ring

lemma scaled_slot12 (z : Point R) (u t : R) :
    parameters (weighted z t) (u*t) 12 = parameters z u 12 * t^8 := by
  change z.o*t^8-((z.A*t^1)^8 + 41*(u*t)^8) = (z.o-(z.A^8 + 41*u^8))*t^8
  ring

#print axioms scaled_slot12

end
end MultiplicationBudget.BReflection.FirstRank
