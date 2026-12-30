import KSFullSmoothPotential

namespace KSSmooth
open Complex KSSeed
open scoped Matrix ContDiff
noncomputable section

def flux (L : LatticeMap) (q : ℤ) (x u v : Pair) :=
  fderiv ℝ (inX L q v) x u - fderiv ℝ (inX L q u) x v

theorem exactCurvature (L : LatticeMap) (q : ℤ) (x u v : Pair) :
    flux L q x u v = eta L q u v-eta L q v u := by
  rw [flux,(inX L q v).hasFDerivAt.fderiv,(inX L q u).hasFDerivAt.fderiv]
  rfl

theorem latticeCurvature (L : LatticeMap) (q : ℤ) (x : Pair) (a b : Period) :
    flux L q x (displacement a) (displacement b) =
      -KSDegree.c*q*((KSDegree.detLine L).D a b) := by
  rw [exactCurvature,eta,eta,L.preserves,L.preserves,KSDegree.normIndex]
  simp [KSDegree.pairIndex,displacement]
  ring

def normalized (L : LatticeMap) (q : ℤ) (x : Pair) (a b : Period) :=
  (-KSDegree.c)⁻¹ * flux L q x (displacement a) (displacement b)

theorem normalizedPair (L : LatticeMap) (q : ℤ) (x : Pair) (a b : Period) :
    normalized L q x a b = (q:ℂ)*((KSDegree.detLine L).D a b) := by
  rw [normalized,latticeCurvature,mul_assoc (-KSDegree.c),inv_mul_cancel_left₀
    (neg_ne_zero.mpr KSDegree.nz)]

def mixedFlux (g h : Period → Period → ℂ) :=
  g KSDegree.X KSDegree.XI*h KSDegree.Y KSDegree.YI +
  h KSDegree.X KSDegree.XI*g KSDegree.Y KSDegree.YI -
  g KSDegree.X KSDegree.Y*h KSDegree.XI KSDegree.YI -
  h KSDegree.X KSDegree.Y*g KSDegree.XI KSDegree.YI +
  g KSDegree.X KSDegree.YI*h KSDegree.XI KSDegree.Y +
  h KSDegree.X KSDegree.YI*g KSDegree.XI KSDegree.Y

theorem pairU (j : Bool) (x : Pair) (a b : Period) :
    normalized (before j) 0 x a b = 0 ∧
      normalized (before j) 1 x a b = ((KSDegree.detLine (before j)).D a b) := by
  simp [normalizedPair]

theorem pairV (j : Bool) (x : Pair) (a b : Period) :
    normalized (mid j) (-2) x a b = (KSDegree.lower j).D a b ∧
      normalized (mid j) 2 x a b = (KSDegree.upper j).D a b := by
  rw [KSDegree.zeroSum]
  simp [normalizedPair,KSDegree.upper,KSDegree.Line.productD]
  constructor <;> ring

theorem weightSixteen (j : Bool) (x : Pair) :
    mixedFlux (normalized (mid j) (-2) x) (normalized (mid j) 2 x) = 16 := by
  have p := (KSDegree.top j).2.2.2
  simp only [KSDegree.mixed,KSDegree.Line.dx,KSDegree.Line.dy] at p
  simp only [mixedFlux,fun a b => (pairV j x a b).1,fun a b => (pairV j x a b).2]
  exact_mod_cast p

end
end KSSmooth