module

public import PairBBound.Small
public import PairBBound.LargeSolve
public import PairBBound.Wedge
public import PairB.Main

/-! PAIR-CHARTS. The homogeneous column at (1,t) becomes a mixed polynomial in two affine coordinates and x₃. -/
@[expose] public section
namespace MultiplicationBudget.PairBBound
open Filter Topology Set ABCCommon Polynomial
noncomputable section

open PairB

variable (z : Data) (t x y r u v c f : ℝ)

def baseline (U : ℝ) := t^3*((z.1 0+U)*z.2.1 3-z.2.1 3*t*z.1 5)

def reciprocal (U h : ℝ) : Mixed where
  w := weight z t
  a := Y₁ z t
  b := -t^3*z.2.2 4 + t^2*z.2.2 2 + t*z.1 6 - t*weight z t*z.1 6 + baseline z t U
  c := -t^3*z.2.2 5 + t^2*weight z t*z.2.1 3 - z.1 0*baseline z t U
  h := h
  j := -t^3*z.1 5
  k := t^2*z.2.2 2+t*z.1 6-z.1 0*h
  l := z.1 0*t^3*z.1 5
  m := t^2*z.2.2 1+t*z.1 5

def fixedInput := reciprocal z t u 0
def fixedRows := reciprocal z t (-t*c) (t^3*z.2.1 3)

def make (z : Data) (t u v c f x : ℝ) :=
  trial z t (x+z.2.1 3*t) u v c f

lemma make_x :
    PairB.x (make z t u v c f x) = ![c+z.1 5,f+z.1 6,x] := by
  funext i
  fin_cases i <;> simp [PairB.x,make,trial]

def Mixed.column (P : Mixed) (X Z x : ℝ) : Column :=
  ![P.first X,P.second X Z x,P.third X Z x]

set_option maxHeartbeats 800000 in
lemma fixedRows_eq :
    hom (make z t u v c f x) 1 t =
      (fixedRows z t c).column (u+t*c) (v+t*f) x := by
  funext i
  fin_cases i <;> simp [hom,make,trial,ta,tc,tf,tC,tJ,ρ,fixedRows,reciprocal,baseline,
    Mixed.column,Mixed.first,Mixed.second,Mixed.third,weight,Y₁] <;> ring

set_option maxHeartbeats 800000 in
lemma fixedInput_eq :
    hom (make z t u v c f x) 1 t =
      (fixedInput z t u).column (u+t*c) (v+t*f) x := by
  funext i
  fin_cases i <;> simp [hom,make,trial,ta,tc,tf,tC,tJ,ρ,fixedInput,reciprocal,baseline,
    Mixed.column,Mixed.first,Mixed.second,Mixed.third,weight,Y₁] <;> ring

end
end MultiplicationBudget.PairBBound
