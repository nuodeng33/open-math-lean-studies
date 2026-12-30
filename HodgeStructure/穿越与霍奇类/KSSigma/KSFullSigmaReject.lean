import KSFullSigmaVector

namespace KSDegree
open Complex KSSeed
open scoped Matrix
noncomputable section

def select : R2 := !![1,0;0,0]

def projector (u v : Column) : R2 :=
  (columns u v).det⁻¹ • !![u 0*v 1,-(u 0*v 0);u 1*v 1,-(u 1*v 0)]

theorem onColumns (u v : Column) (h : (columns u v).det ≠ 0) :
    projector u v * columns u v = columns u v * select := by
  have t : (columns u v).det = u 0*v 1-v 0*u 1 := by simp [columns,Matrix.det_fin_two]
  rw [t] at h
  rw [projector,smul_mul_assoc]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,columns,Matrix.det_fin_two,select,h]
  all_goals field_simp [h]
  all_goals ring

theorem diagonalCommutes (a b : ℂ) :
    select * !![a,0;0,b] = !![a,0;0,b] * select := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [select,Matrix.mul_apply,Fin.sum_univ_two]

theorem nonScalar (a : ℂ) : a • (1:R2) ≠ select := by
  intro h
  have r := congrFun (congrFun h 0) 0
  have s := congrFun (congrFun h 1) 1
  simp [select] at r s
  exact one_ne_zero (r.symm.trans s)

namespace Vector
variable {M : LatticeMap} {L H : Line} {w v : Pair → Column}
    (s : Vector M L w) (r : Vector M H v)
include s r

theorem projectedBoth (h : ∀ z, spread w v z ≠ 0) :
    M.bundleEnd (fun z => projector (w z) (v z)) := by
  have u := ((s.wedge r).entire).inv h
  refine ⟨?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j
    · exact u.mul ((s.entire 0).mul (r.entire 1))
    · exact u.mul ((s.entire 0).mul (r.entire 0)).neg
    · exact u.mul ((s.entire 1).mul (r.entire 1))
    exact u.mul ((s.entire 1).mul (r.entire 0)).neg
  intro a z
  have e : IsUnit (columns (w z) (v z)) :=
    by rw [Matrix.isUnit_iff_isUnit_det];exact isUnit_iff_ne_zero.mpr (h _)
  apply e.mul_right_cancel
  rw [mul_assoc,mul_assoc,onColumns _ _ (h z),←mul_assoc (M.pull a z),s.both r,
      ←mul_assoc,onColumns _ _ (h _),mul_assoc,mul_assoc,diagonalCommutes]

theorem ruledOut :
    ¬ (∀ z, spread w v z ≠ 0) := by
  intro h
  obtain ⟨c,hc⟩ := M.simple (s.projectedBoth r h)
  have k := onColumns _ _ (h 0)
  rw [hc 0,smul_mul_assoc,one_mul] at k
  have e : IsUnit (columns (w 0) (v 0)) :=
    by rw [Matrix.isUnit_iff_isUnit_det];exact isUnit_iff_ne_zero.mpr (h _)
  apply nonScalar c
  apply e.mul_left_cancel
  rw [mul_smul_comm,mul_one,k]

theorem aligned (ineq : 2*((detLine M).ratio (L.product H)).dx +
       ((detLine M).ratio (L.product H)).dy ≤ 0) (z : Pair) :
    spread w v z = 0 := by
  by_contra p
  exact s.ruledOut r ((s.wedge r).unit ⟨z,p⟩ ineq)

end Vector
end
end KSDegree