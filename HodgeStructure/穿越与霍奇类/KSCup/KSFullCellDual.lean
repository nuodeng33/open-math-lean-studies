import KSFullCellNormal

namespace KSCell
open KSOperator KSUnary KSKoszul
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
    targetMap (take (KSTurn.first s p i) w m z) =
      endMap i (before ((transpose U W).reverse X.2).val w m z)
        (suffix ((evaluation U).reverse X.1).val w m z)

def atMiddle (p i j : Bool) :=
  let X := s.middle i j p
  let t := slots (Reflection.which i j)
  let U := incoming L t i
  let W := ambient L t p
  let Z := outgoing L t j
  ∀ n (w : Cell n) m z,
    middleMap (invert (take (KSTurn.middle s p i j) w m z)) =
      middle (before ((transpose W Z).reverse X.2).val w m z)
        (suffix ((transpose U W).reverse X.1).val w m z)

def atEnd (p i : Bool) :=
  let X := s.closing p i
  let U := ambient L (slots 5) p
  let W := outgoing L (slots 5) i
  ∀ n (w : Cell n) m z,
    sourceMap (R:=ℂ) (take (KSTurn.final s p i) w m z) =
      beginMap (!i) (before ((identity (dual W)).reverse X.2).val w m z)
        (suffix ((transpose U W).reverse X.1).val w m z)

end
end KSCell