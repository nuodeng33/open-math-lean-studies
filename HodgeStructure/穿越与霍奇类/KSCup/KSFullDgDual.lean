import KSFullDgNormal

namespace KSDg
open KSKoszul KSUnary
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (Γ V slots incoming outgoing ambient)
open KSPlane (Cell)
open KSSeed (LatticeMap)
open KSLocal (Reflection)
variable {L : LatticeMap} (s : KSSingle.Twelve L)

open KSTurn (evaluation transpose identity dual)

def atStart (p i : Bool) :=
  let X := s.opening p i
  let U := incoming L (slots 4) i
  let W := ambient L (slots 4) p
  ∀ n (w : Cell n) m z,
    targetMap (KSCell.take (KSTurn.first s p i) w m z) =
      full KSOperator.intoOne (last i) (stream ((transpose U W).reverse X.2).val m z)
        (stream ((evaluation U).reverse X.1).val m z) n (word w)

def atMiddle (p i j : Bool) :=
  let X := s.middle i j p
  let t := slots (Reflection.which i j)
  let U := incoming L t i
  let W := ambient L t p
  let Z := outgoing L t j
  ∀ n (w : Cell n) m z,
    middleMap (invert (KSCell.take (KSTurn.middle s p i j) w m z)) =
      full KSOperator.fromOne KSOperator.intoOne (stream ((transpose W Z).reverse X.2).val m z)
        (stream ((transpose U W).reverse X.1).val m z) n (word w)

def atEnd (p i : Bool) :=
  let X := s.closing p i
  let U := ambient L (slots 5) p
  let W := outgoing L (slots 5) i
  ∀ n (w : Cell n) m z,
    sourceMap (R:=ℂ) (KSCell.take (KSTurn.final s p i) w m z) =
      full (first (R:=ℂ) (!i)) KSOperator.fromOne (stream ((identity (dual W)).reverse X.2).val m z)
        (stream ((transpose U W).reverse X.1).val m z) n (word w)

end
end KSDg