import SecondFiniteChartRank
import SixthRatJetSound

namespace MultiplicationBudget.BReflection.QuarterRank
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
variable {E:Type} [Field E] [Algebra ℚ E]
set_option maxHeartbeats 500000

/-- Literal support test for an original radix-64 monomial. Variables with
zero exponent need not belong to the eventual surviving intermediate field. -/
def secondKeySupport (S:Finset ℕ):ℕ→ℕ→ℕ→Bool
  | 0,_,_=>true
  | n+1,i,k=>(decide (k%64=0∨i∈S)) && secondKeySupport S n (i+1) (k/64)

def secondRowSupport (S:Finset ℕ) (n:ℕ) (p:RP):Bool:=
  p.all (fun a=>secondKeySupport S n 0 a.1)

/-- Exact membership of the original sparse monomial in a surviving field.
No eliminated coordinate is required to be known a priori. -/
theorem secondKeySupport_mem (F:IntermediateField ℚ E) (S:Finset ℕ) (x:ℕ→E)
    (hx:∀ i∈S,x i∈F):∀ n i k,secondKeySupport S n i k=true→evalMKey x n i k∈F
  | 0,_,_,_=>F.one_mem
  | n+1,i,k,h=>by
    simp only [secondKeySupport,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [evalMKey]
    apply F.mul_mem _ (secondKeySupport_mem F S x hx n (i+1) (k/64) h.2)
    rcases h.1 with h0|hi
    · rw [h0,pow_zero];exact F.one_mem
    · exact pow_mem (hx i hi) _

theorem secondRowSupport_mem (F:IntermediateField ℚ E) (S:Finset ℕ) (x:ℕ→E)
    (hx:∀ i∈S,x i∈F) (n:ℕ):∀ p:RP,secondRowSupport S n p=true→evalR n x p∈F
  | [],_=>F.zero_mem
  | (m,c)::p,h=>by
    simp only [secondRowSupport,List.all_cons,Bool.and_eq_true] at h
    rw [evalR]
    exact F.add_mem (F.mul_mem (F.algebraMap_mem c) (secondKeySupport_mem F S x hx n 0 m h.1))
      (secondRowSupport_mem F S x hx n p h.2)

/-- The exact expanded solution after constant pivot elimination is a
polynomial in the surviving original coordinates. This consumes the
kernel-checked recorded support and actual evaluated solution equality. -/
theorem secondExpandedSolution_mem (F:IntermediateField ℚ E) (S:Finset ℕ) (x:ℕ→E)
    (hx:∀ i∈S,x i∈F) (n j:ℕ) (p:RP)
    (hcheck:secondRowSupport S n p=true) (he:x j=evalR n x p):x j∈F:=by
  rw [he]
  exact secondRowSupport_mem F S x hx n p hcheck

#print axioms secondKeySupport_mem
#print axioms secondRowSupport_mem
#print axioms secondExpandedSolution_mem
end
end MultiplicationBudget.BReflection.QuarterRank
