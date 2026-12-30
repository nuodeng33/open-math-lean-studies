import KSFullCellEvaluation

namespace KSCell
open KSOperator KSUnary KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (Γ V slots incoming outgoing ambient)
open KSPlane (Cell)
open KSSeed (LatticeMap)
open KSLocal (Reflection)
variable {L : LatticeMap} (s : KSSingle.Twelve L)

def left :=
  (∀ p i n (w : Cell n) m z, let X := s.opening p i
    sourceMap (R:=ℂ) (take (KSArrow.initial L p i X) w m z) =
      beginMap (!i) (before X.1.val w m z) (suffix X.2.val w m z)) ∧
  (∀ i j p n (w : Cell n) m z, let X := s.middle i j p
    middleMap (take (KSArrow.middle L i j p X) w m z) =
      middle (before X.1.val w m z) (suffix X.2.val w m z)) ∧
  (∀ p i n (w : Cell n) m z, let X := s.closing p i
    targetMap (take (KSArrow.final L p i X) w m z) =
      endMap i (before X.1.val w m z) (suffix X.2.val w m z))

theorem forward : left s := by
  refine ⟨?_,?_,?_⟩
  · intro p i n w m z X
    exact start (incoming L (slots 4) i) (ambient L (slots 4) p) (!i) w m z X.1.val X.2.val
  · intro i j p n w m z X
    let t := slots (Reflection.which i j)
    exact between (incoming L t i) (ambient L t p) (outgoing L t j)
      false w m z X.1.val X.2.val
  intro p i n w m z X
  exact finish (ambient L (slots 5) p) (outgoing L (slots 5) i) i w m z X.1.val X.2.val

end
end KSCell