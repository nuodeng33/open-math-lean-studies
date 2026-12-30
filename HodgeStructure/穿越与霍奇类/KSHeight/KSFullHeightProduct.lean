import KSFullHeightLine

namespace KSHeight
open KSSeed KSOuter KSDegree Finset
open scoped Matrix Manifold ContDiff
noncomputable section

variable {I : Type*} [Fintype I]

def pack (L : I → Line) : Line where
  F a z := ∏ i, (L i).F a z
  unit a z := prod_ne_zero_iff.mpr fun _ _ => (L _).unit _ _
  cont a := continuous_finsetProd _ fun i _ => (L i).cont a
  add a b z := by simp only [Line.add,prod_mul_distrib]

theorem testPack (L : I → Line) : test (pack L) = ∑ i, test (L i) := by
  let g (a : Period) (z : Pair) := ∑ i, (L i).logF a z
  have c (a : Period) : Continuous (g a) :=
    continuous_finsetSum _ fun i _ => (L i).logCont a
  have p (a : Period) (z : Pair) : Complex.exp (g a z) = (pack L).F a z := by
    simp only [g,Complex.exp_sum,Line.expLog,pack]
  apply Line.cancelD
  simp only [test,Int.cast_sum,mul_sum]
  rw [←(pack L).direction _ _ (c _) (c _) (p _) (p _) 0]
  conv_rhs =>
    arg 2
    ext i
    rw [←(L i).crossD _ _ 0]
  simp only [g,Line.cross,sum_sub_distrib]

def head (b : Bool) : Fin 2 := if b then 1 else 0

def stripe (L : Line) (b : Bool) (u : Fin 2) : Line :=
  let J := L.product L
  if u = head b then zeroLine.ratio J else J

theorem stripeTest (j b : Bool) (u : Fin 2) (r : ℤ) (v : Pair) :
    test (stripe (reparam (detLine (mid j)) r v) b u) =
      if u = head b then 2*r^2 else -(2*r^2) := by
  by_cases e : u = head b
  · rw [stripe,ite_eq_left e,ite_eq_left e,test,Line.ratioD,zeroClass,Line.productD,
         ←test,paramIndex,delta]
    ring
  rw [stripe,ite_eq_right e,ite_eq_right e,test,Line.productD,←test,paramIndex,delta]
  ring

theorem stripeUpper (j b : Bool) (u : Fin 2) (r : ℤ) (v : Pair) :
    test (stripe (reparam (detLine (mid j)) r v) b u) ≤ 2*r^2 := by
  rw [stripeTest]
  split
  · exact le_rfl
  exact neg_le_self (by positivity)

end
end KSHeight