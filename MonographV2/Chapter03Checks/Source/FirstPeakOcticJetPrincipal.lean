import FirstPeakOcticJetOps
import FirstPeakOcticPairedFlip

/-! Evaluation of a principal scalar word in the common polynomial system. The degree-26 label contributes together with the degree-28 and degree-30 coefficients. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

open Residual
variable {K : Type} [Field K]
def principal (x : ℕ → K) : Paired.Point K :=
  ⟨x 5,x 6,x 8,1,x 7,x 1,x 3,x 9,x 2,x 4,x 10,x 13,1,
    x 16-7*x 11*x 14/8+35*x 11^3/128,-x 12/8,-x 11^3/512⟩

variable [CharZero K]

theorem read_block (x : ℕ → K) (q : ℚ) (l : List ℕ) (t : Terms) :
    (sumTerms ((l,[(0,q)])::t)).read x=
      Rates.product (inputAt x) l*algebraMap ℚ K q+(sumTerms t).read x := by
  rw [sumTerms,Expr.read_add,Expr.read_mul,word_read]
  change _*(num q).read x+_=_
  rw [num_read]

theorem empty_read (x : ℕ → K) : (sumTerms []).read x=0 := rfl

#print axioms principal
#print axioms read_block
#print axioms empty_read
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
