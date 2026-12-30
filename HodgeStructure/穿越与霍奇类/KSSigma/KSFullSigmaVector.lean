import KSFullSigmaScale

namespace KSDegree
open Complex KSSeed
open scoped Matrix
noncomputable section

structure Vector (M : LatticeMap) (L : Line) (w : Pair → Column) : Prop where
  entire : ∀ i, Differentiable ℂ (fun z => w z i)
  relation : ∀ a z, M.pull a z *ᵥ w z = L.F a z • w (z+displacement a)

def columns (x y : Column) : R2 := !![x 0,y 0;x 1,y 1]
def spread (w v : Pair → Column) (z : Pair) := (columns (w z) (v z)).det

theorem transport (T : R2) (x y : Column) :
    T * columns x y = columns (T *ᵥ x) (T *ᵥ y) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [columns,Matrix.mul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

theorem rescale (c d : ℂ) (x y : Column) :
    columns (c • x) (d • y) = columns x y * !![c,0;0,d] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [columns,Matrix.mul_apply,Fin.sum_univ_two,mul_comm]

namespace Vector
variable {M : LatticeMap} {L H : Line} {w v : Pair → Column} (s : Vector M L w)
include s

theorem projected : Scalar ((detLine M).ratio L) (fun z => w z 1) := by
  refine ⟨s.entire 1,?_⟩
  intro a z
  have t := congrFun (s.relation a z) 1
  rw [M.mulDiag,Pi.smul_apply,smul_eq_mul] at t
  change w _ 1 = M.factor a z/L.F a z * w z 1
  field_simp [L.unit]
  linear_combination -t

theorem lowerLine (h : ∀ z, w z 1 = 0) : Scalar (zeroLine.ratio L) (fun z => w z 0) := by
  refine ⟨s.entire 0,?_⟩
  intro a z
  have t := congrFun (s.relation a z) 0
  simp [LatticeMap.pull,step,Matrix.mulVec,dotProduct,Fin.sum_univ_two,h] at t
  change w _ 0 = 1/L.F a z * w z 0
  field_simp [L.unit]
  linear_combination -t

theorem both (r : Vector M H v) (a : Period) (z : Pair) :
    M.pull a z * columns (w z) (v z) = columns (w (z+displacement a)) (v (z+displacement a)) *
      !![L.F a z,0;0,H.F a z] := by
  rw [transport,s.relation,r.relation,rescale]

theorem wedge (r : Vector M H v) :
    Scalar ((detLine M).ratio (L.product H)) (spread w v) := by
  have a : Differentiable ℂ (spread w v) := by
    unfold spread
    simp [columns,Matrix.det_fin_two]
    exact ((s.entire 0).mul (r.entire 1)).sub ((r.entire 0).mul (s.entire 1))
  refine ⟨a,?_⟩
  intro b z
  have k := congrArg Matrix.det (s.both r b z)
  rw [Matrix.det_mul,Matrix.det_mul,M.detPull] at k
  have p : (!![L.F b z,0;0,H.F b z] : R2).det = L.F b z*H.F b z := by
    simp [Matrix.det_fin_two]
  rw [p] at k
  change spread w v _ = M.factor b z/(L.F b z*H.F b z)*spread w v z
  unfold spread
  field_simp [L.unit,H.unit]
  linear_combination -k

theorem nontrivial (nz : ∃ z, w z ≠ 0) (e : 0<2*L.dx+L.dy) :
    ∃ z, w z 1 ≠ 0 := by
  by_contra! p
  obtain ⟨z,n⟩ := nz
  have q : w z 0 ≠ 0 := by
    intro h
    apply n
    funext i
    fin_cases i <;> simp [p,h]
  obtain ⟨a,b⟩ := (s.lowerLine p).bounds ⟨z,q⟩
  rw [Line.dx,Line.ratioD,zeroClass] at a
  rw [Line.dy,Line.ratioD,zeroClass] at b
  unfold Line.dx Line.dy at e
  omega

end Vector
end
end KSDegree