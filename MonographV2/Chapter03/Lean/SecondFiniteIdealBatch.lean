import SecondFiniteIdealCertificate

namespace MF25.ReflectionSixthPacket.RatJet
noncomputable section
variable {A:Type*} [CommRing A] [Algebra ℚ A]

/-- A literal ideal identity from the original chart elimination graph. -/
structure SecondIdealEdge where
  old : RP
  new : RP
  divisor : RP
  quotient : RP

def secondIdealEdgeCheck (n:ℕ) (e:SecondIdealEdge):Bool:=
  secondIdealCheck n e.old e.new e.divisor e.quotient

/-- One kernel-checked finite batch discharges every original identity it
contains. No numerical oracle and no expansion of the original source
maps are used by the proof. -/
theorem secondIdealBatch_sound (n:ℕ) (es:List SecondIdealEdge)
    (h:es.all (secondIdealEdgeCheck n)=true) (e:SecondIdealEdge) (he:e∈es) (x:ℕ→A):
    evalR n x e.old-evalR n x e.new=evalR n x e.divisor*evalR n x e.quotient:=by
  exact secondIdealCheck_sound n x _ _ _ _ (List.all_eq_true.mp h e he)

theorem secondIdealBatch_preserve (n:ℕ) (es:List SecondIdealEdge)
    (h:es.all (secondIdealEdgeCheck n)=true) (e:SecondIdealEdge) (he:e∈es) (x:ℕ→A)
    (hz:evalR n x e.divisor=0):evalR n x e.old=evalR n x e.new:=by
  have H:=secondIdealBatch_sound n es h e he x
  rw [hz,zero_mul] at H
  exact sub_eq_zero.mp H

#print axioms secondIdealBatch_sound
#print axioms secondIdealBatch_preserve
end
end MF25.ReflectionSixthPacket.RatJet
