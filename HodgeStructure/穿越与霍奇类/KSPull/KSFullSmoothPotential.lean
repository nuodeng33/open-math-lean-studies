import KSFullSmoothDiagonal

namespace KSSmooth
open Complex KSSeed
open scoped Matrix ContDiff
noncomputable section

def eta (L : LatticeMap) (q : ℤ) (x v : Pair) :=
  q*KSDegree.c*((L.matrix x).2.im * ((L.matrix v).2.re:ℂ)
    - (L.matrix x).1.im * ((L.matrix v).1.re:ℂ))

theorem etaAddX (L : LatticeMap) (q : ℤ) (x y u : Pair) :
    eta L q (x+y) u = eta L q x u + eta L q y u := by
  simp [eta]
  ring

theorem etaAddV (L : LatticeMap) (q : ℤ) (x u v : Pair) :
    eta L q x (u+v) = eta L q x u+eta L q x v := by
  simp [eta]
  ring

theorem etaScaleX (L : LatticeMap) (q : ℤ) (x v : Pair) (r : ℝ) :
    eta L q (r • x) v = r • eta L q x v := by
  simp [eta,←Complex.coe_smul]
  ring

theorem etaScaleV (L : LatticeMap) (q : ℤ) (x v : Pair) (r : ℝ) :
    eta L q x (r • v) = r • eta L q x v := by
  simp [eta,←Complex.coe_smul]
  ring

def inX (L : LatticeMap) (q : ℤ) (v : Pair) : Pair →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun x := eta L q x v
    map_add' x y := etaAddX L q x y v
    map_smul' r x := etaScaleX L q x v r }

def inV (L : LatticeMap) (q : ℤ) (x : Pair) : Pair →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun v := eta L q x v
    map_add' u v := etaAddV L q x u v
    map_smul' r v := etaScaleV L q x v r }

def chi (L : LatticeMap) (q : ℤ) (a : Period) (x : Pair) :=
  Complex.exp (-eta L q (displacement a) x)

theorem chiOne (L : LatticeMap) (a : Period) (x : Pair) :
    chi L 1 a x = turn L a x := by
  rw [chi,turn,rotation,spinBase,spinBase,←Complex.exp_sub]
  congr 1
  rw [eta,L.preserves]
  simp [displacement]
  ring

theorem chiTwo (L : LatticeMap) (a : Period) (x : Pair) :
    chi L 2 a x = (turn L a x)^2 ∧ chi L (-2) a x = (turn L a x)⁻¹^2 := by
  rw [←chiOne]
  unfold chi eta
  constructor
  · rw [←Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [←Complex.exp_neg,←Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

theorem chiDerivative (L : LatticeMap) (q : ℤ) (a : Period) (x v : Pair) :
    fderiv ℝ (chi L q a) x v = chi L q a x * (-eta L q (displacement a) v) := by
  have p := (((-inV L q (displacement a)).hasFDerivAt (x:=x)).cexp).fderiv
  exact congrArg (fun t : Pair →L[ℝ] ℂ => t v) p

theorem gaugeLaw (L : LatticeMap) (q : ℤ) (a : Period) (x v : Pair) :
    fderiv ℝ (chi L q a) x v + eta L q (x+displacement a) v * chi L q a x =
      chi L q a x*eta L q x v := by
  rw [chiDerivative,etaAddX]
  ring

theorem etaAnti (L : LatticeMap) (q : ℤ) (x v : Pair) :
    star (eta L q x v) = -eta L q x v := by
  apply Complex.ext <;>
    simp [eta,KSDegree.c,Complex.mul_re,Complex.mul_im]

end
end KSSmooth