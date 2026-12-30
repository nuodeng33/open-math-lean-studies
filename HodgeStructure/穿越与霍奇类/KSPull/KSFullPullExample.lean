import KSFullPullIntegral

namespace KSPull
open KSSeed KSChern KSClifford KSTorus KSSmooth MeasureTheory
open scoped Matrix Matrix.Norms.Operator ContDiff
noncomputable section

def axis (i j k l : KSFull.C) : Map where
  π := LinearMap.toContinuousLinearMap {
    toFun x := ((x i:ℂ)+x j*Complex.I,(x k:ℂ)+x l*Complex.I)
    map_add' := by intro x y;apply Prod.ext <;> simp <;> ring
    map_smul' := by
      intro r x
      apply Prod.ext <;> simp [Complex.real_smul] <;> ring }
  labels := {
    toFun a := ((a i,a j),(a k,a l))
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
  base := by
    intro a
    change ((lattice a i:ℂ)+lattice a j*Complex.I,(lattice a k:ℂ)+lattice a l*Complex.I) =
      displacement ((a i,a j),(a k,a l))
    simp [lattice,displacement]

theorem blockClass (j : Bool) :
    let M := axis 0 1 2 3
    let a := unitCoord (0:KSFull.C)
    let b := unitCoord (1:KSFull.C)
    let c := unitCoord (2:KSFull.C)
    let d := unitCoord (3:KSFull.C)
    evaluated (trueConn M (original (before j))) a b c d = -1 ∧
    evaluated (trueConn M (lifted (mid j))) a b c d / 2 = -8 := by
  dsimp only
  constructor
  · apply originalRead <;> decide
  apply liftedRead <;> decide

def sum (M N : Map) : Map where
  π := M.π + N.π
  labels := M.labels + N.labels
  base a := by
    change M.π (lattice a)+N.π (lattice a) = displacement (M.labels a+N.labels a)
    rw [M.base,N.base,displace]

def scale (n : ℤ) (M : Map) : Map where
  π := (n:ℝ) • M.π
  labels := n • M.labels
  base a := by
    change (n:ℝ) • M.π (lattice a) = displacement (n • M.labels a)
    rw [M.base,Int.cast_smul_eq_zsmul]
    change n • KSDegree.periods _ = KSDegree.periods (n • M.labels a)
    rw [map_zsmul]

theorem rows (M : Map) (j : Bool) (a b c d : KSFull.C → ℤ) :
    evaluated (trueConn M (lifted (mid j))) a b c d / 2 =
      pfLabel (mid j) (M.labels a) (M.labels b) (M.labels c) (M.labels d)*4 := by
  rw [actualRead]
  push_cast
  ring

end
end KSPull