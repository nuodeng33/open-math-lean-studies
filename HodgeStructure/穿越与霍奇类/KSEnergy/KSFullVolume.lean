import KSFullCalibrate

namespace KSVolume
open KSClifford
noncomputable section
variable {N : Type*} [Fintype N]

def wedge (x y z : Mat ℝ N) :=
   x*y*z - x*z*y - y*x*z + y*z*x + z*x*y - z*y*x

def blend (r : Fin 3 → ℝ) (x y z : Mat ℝ N) := r 0 • x + r 1 • y + r 2 • z

theorem left (r : Fin 3 → ℝ) (x y z b c : Mat ℝ N) :
    wedge (blend r x y z) b c =
      r 0 • wedge x b c + r 1 • wedge y b c + r 2 • wedge z b c := by
  simp only [wedge,blend,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,smul_add,smul_sub]
  abel

theorem cycle (x y z : Mat ℝ N) : wedge x y z = wedge y z x := by
  unfold wedge
  abel

theorem flip (x y z : Mat ℝ N) : wedge x y z = -wedge y x z := by
  unfold wedge
  abel

theorem twice (x z : Mat ℝ N) : wedge x x z = 0 := by
  unfold wedge
  abel

theorem twiceRight (x z : Mat ℝ N) : wedge x z z = 0 := by rw [cycle,twice]
theorem twiceEnds (x z : Mat ℝ N) : wedge x z x = 0 := by rw [cycle,twiceRight]

theorem right (r : Fin 3 → ℝ) (x y z a b : Mat ℝ N) :
    wedge a b (blend r x y z) =
      r 0 • wedge a b x + r 1 • wedge a b y + r 2 • wedge a b z := by
  rw [cycle,cycle,left,cycle x a b,cycle y a b,cycle z a b]

theorem mid (r : Fin 3 → ℝ) (x y z a c : Mat ℝ N) :
    wedge a (blend r x y z) c =
      r 0 • wedge a x c + r 1 • wedge a y c + r 2 • wedge a z c := by
  rw [cycle,left,←cycle a x c,←cycle a y c,←cycle a z c]

theorem determinant (A : Matrix (Fin 3) (Fin 3) ℝ) (x y z : Mat ℝ N) :
    wedge (blend (A 0) x y z) (blend (A 1) x y z) (blend (A 2) x y z) =
      A.det • wedge x y z := by
  have yzx : wedge y z x = wedge x y z := (cycle _ _ _).symm
  have zxy : wedge z x y = wedge x y z := cycle _ _ _
  have yxz : wedge y x z = -wedge x y z := flip _ _ _
  have xzy : wedge x z y = -wedge x y z := by rw [flip,zxy]
  have zyx : wedge z y x = -wedge x y z := by rw [flip,yzx]
  simp only [left,mid,right,twice,twiceRight,twiceEnds,yzx,zxy,yxz,xzy,zyx,
    smul_zero,add_zero,zero_add,Matrix.det_fin_three]
  module

theorem anti {x y z : Mat ℝ N} (a : y*x = -(x*y)) (b : z*x = -(x*z))
    (c : z*y = -(y*z)) : wedge x y z = (6:ℝ) • (x*y*z) := by
  have k : x*z*y = -(x*y*z) := by rw [Matrix.mul_assoc,c,mul_neg,←Matrix.mul_assoc]
  have l : y*z*x = x*y*z := by
    rw [Matrix.mul_assoc,b,mul_neg,←Matrix.mul_assoc,a,neg_mul,neg_neg]
  rw [wedge,k,a,neg_mul,l,b,neg_mul,k,neg_neg,c,neg_mul,l]
  module

end
end KSVolume
