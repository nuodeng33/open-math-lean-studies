import KSFullActiveTestLeft

namespace KSActiveTest
open CategoryTheory CategoryTheory.Limits KSFixedSide
open scoped Matrix Manifold ContDiff
noncomputable section

open KSCocycleRows (Row)
open KSDeck (V)
open KSValuation (fibre atLift act)
open KSConductor (mapped)
open KSAnchor (Mark sees)
open KSBoxMap (functor)
open KSContractSlot (Test)
open KSScanSplit (AtZero)
open scoped KSSite KSOctet KSProbe KSSlit

variable (k : Fin 6) (p : V) {l : Fin 6} {q : V} {B : Row}

def liveRight (r : Mark ((mapped l q).obj B) 0) :
    AtZero functor.flip B (atLift k p) (readRight k p l q) where
  includeAt X := intoRight k p X r.y
  readAt X := backRight k p X r.a
  recovered X := returnedRight _ _ _ _ X r.split
  naturalIn {X Y} f := by
    have w := intoRightNatural f (𝟙 (B.X 0)) r.y k p
    erw [unit l q (M:=B.X 0) r.y] at w
    exact w
  naturalOut {X Y} f := by
    apply backRightNatural f (𝟙 (B.X 0)) r.a r.a k p
    exact fun z => congrArg r.a (unit _ _ z)
  closed X := by
    have w := intoRightNatural (𝟙 X) (B.d 0 1) r.y k p
    rw [shut r,intoRightZero,comp_zero] at w
    exact w
  kills X := by
    have w := backRightNatural (𝟙 X) (B.d (-1) 0) 0 r.a k p (gone r)
    rw [backRightZero,zero_comp] at w
    exact w

end
end KSActiveTest