import KSFullDgDual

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

theorem turnStart (p i : Bool) : atStart s p i := by
  unfold atStart
  cases i <;> intro X U W n w m z
  · exact actualEnd (dual W) (dual U) false w m z
      ((transpose U W).reverse X.2).val ((evaluation U).reverse X.1).val
  exact actualEnd (dual W) (dual U) true w m z
    ((transpose U W).reverse X.2).val ((evaluation U).reverse X.1).val

theorem turnMiddle (p i j : Bool) : atMiddle s p i j := by
  unfold atMiddle
  intro X t U W Z n w m z
  exact actualMiddle (dual Z) (dual W) (dual U) true w m z
    ((transpose W Z).reverse X.2).val ((transpose U W).reverse X.1).val

theorem turnEnd (p i : Bool) : atEnd s p i := by
  unfold atEnd
  cases i <;> intro X U W n w m z
  · exact actualStart (dual W) (dual U) true w m z
      ((identity (dual W)).reverse X.2).val ((transpose U W).reverse X.1).val
  exact actualStart (dual W) (dual U) false w m z
    ((identity (dual W)).reverse X.2).val ((transpose U W).reverse X.1).val

def right := (∀ p i, atStart s p i) ∧ (∀ p i j, atMiddle s p i j) ∧ (∀ p i, atEnd s p i)

theorem backward : right s := ⟨turnStart s,turnMiddle s,turnEnd s⟩

end
end KSDg