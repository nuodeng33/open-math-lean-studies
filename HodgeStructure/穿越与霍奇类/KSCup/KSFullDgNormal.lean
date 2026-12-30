import KSFullDgProducts

namespace KSDg
open KSKoszul KSUnary
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (Γ V slots incoming outgoing ambient)
open KSPlane (Cell)
open KSSeed (LatticeMap)
open KSLocal (Reflection)
variable {L : LatticeMap} (s : KSSingle.Twelve L)

def left :=
  (∀ p i n (w : Cell n) m z, let X := s.opening p i
    sourceMap (R:=ℂ) (KSCell.take (KSArrow.initial L p i X) w m z) =
      full (first (R:=ℂ) (!i)) KSOperator.fromOne (stream X.1.val m z)
        (stream X.2.val m z) n (word w)) ∧
  (∀ i j p n (w : Cell n) m z, let X := s.middle i j p
    middleMap (KSCell.take (KSArrow.middle L i j p X) w m z) =
      full KSOperator.fromOne KSOperator.intoOne (stream X.1.val m z)
        (stream X.2.val m z) n (word w)) ∧
  (∀ p i n (w : Cell n) m z, let X := s.closing p i
    targetMap (KSCell.take (KSArrow.final L p i X) w m z) =
      full KSOperator.intoOne (last i) (stream X.1.val m z)
        (stream X.2.val m z) n (word w))

theorem forward : left s := by
  refine ⟨?_,?_,?_⟩
  · intro p i n w m z X
    exact actualStart (incoming L (slots 4) i) (ambient L (slots 4) p) (!i) w m z X.1.val X.2.val
  · intro i j p n w m z X
    let t := slots (Reflection.which i j)
    exact actualMiddle (incoming L t i) (ambient L t p) (outgoing L t j)
      false w m z X.1.val X.2.val
  intro p i n w m z X
  exact actualEnd (ambient L (slots 5) p) (outgoing L (slots 5) i) i w m z X.1.val X.2.val

end
end KSDg