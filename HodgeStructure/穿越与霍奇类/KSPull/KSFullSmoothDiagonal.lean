import KSFullSmoothUnit

namespace KSSmooth
open Complex KSSeed
open scoped Matrix ContDiff
noncomputable section

def gaugeU (L : LatticeMap) (z : Pair) :=
  smoothFrame (L.matrix z)*diag 1 (height (L.matrix z))

def gaugeV (L : LatticeMap) (z : Pair) :=
  smoothFrame ((doubled L).matrix z) *
   diag ((height (L.matrix z))⁻¹^2) ((height (L.matrix z))^2)

def weightL (L : LatticeMap) (z : Pair) := height (L.matrix z)
def turn (L : LatticeMap) (a : Period) (z : Pair) := rotation (L.indices a) (L.matrix z)

theorem workingU (L : LatticeMap) (z : Pair) : IsUnit (gaugeU L z) := by
  rw [Matrix.isUnit_iff_isUnit_det,gaugeU,Matrix.det_mul,frameDet,diagDet]
  simpa [isUnit_iff_ne_zero] using heightUnit (L.matrix z)

theorem workingV (L : LatticeMap) (z : Pair) : IsUnit (gaugeV L z) := by
  rw [Matrix.isUnit_iff_isUnit_det,gaugeV,Matrix.det_mul,frameDet,diagDet]
  simp [isUnit_iff_ne_zero,heightUnit]

theorem heightL (L : LatticeMap) : ContDiff ℝ ∞ (weightL L) :=
  heightSmooth.comp (L.matrix.restrictScalars ℝ).contDiff

theorem frameL (L : LatticeMap) :
    regular (fun z => smoothFrame (L.matrix z)) :=
  fun i j => (realSmooth i j).comp (L.matrix.restrictScalars ℝ).contDiff

theorem gaugeUSmooth (L : LatticeMap) : regular (gaugeU L) := by
  exact (frameL L).mul (diagSmooth contDiff_const (heightL L))

theorem gaugeVSmooth (L : LatticeMap) : regular (gaugeV L) := by
  exact (frameL (doubled L)).mul (diagSmooth (((heightL L).inv (fun _ => heightUnit _)).pow 2)
    ((heightL L).pow 2))

theorem oneStep (L : LatticeMap) (a : Period) (z : Pair) :
    L.factor a z * weightL L z = weightL L (z+displacement a)*turn L a z := by
  rw [LatticeMap.factor,weightL,weightL,turn,map_add,L.preserves]
  exact ratioLaw _ _

theorem separate (L : LatticeMap) (a : Period) (z : Pair) :
    L.pull a z * smoothFrame (L.matrix z) =
      smoothFrame (L.matrix (z+displacement a)) * diag 1 (L.factor a z) := by
  rw [LatticeMap.pull,map_add,L.preserves,direct]
  rfl

theorem unitaryU (L : LatticeMap) (a : Period) (z : Pair) :
    L.pull a z * gaugeU L z = gaugeU L (z+displacement a) * diag 1 (turn L a z) := by
  rw [gaugeU,gaugeU,←mul_assoc,separate,mul_assoc,mul_assoc,diagProd,diagProd]
  exact congrArg (fun y => smoothFrame (L.matrix (z+displacement a))*diag (1*1) y)
    (oneStep L a z)

theorem unitaryV (L : LatticeMap) (a : Period) (z : Pair) :
    L.twist a z * gaugeV L z =
      gaugeV L (z+displacement a) * diag ((turn L a z)⁻¹^2) ((turn L a z)^2) := by
  rw [LatticeMap.twist,smul_mul_assoc,gaugeV,gaugeV,←mul_assoc,separate,determinantLine,
    mul_assoc,mul_assoc,diagProd,diagProd,←mul_smul_comm,diagScale]
  have t : L.factor a z * height (L.matrix z) = height (L.matrix (z+displacement a))*turn L a z :=
    oneStep L a z
  refine congrArg (fun U => smoothFrame ((doubled L).matrix (z+displacement a))*U) (congrArg₂ diag ?_ ?_)
  · rw [one_mul,←mul_pow,←mul_pow,←mul_inv,←mul_inv,t]
  rw [←mul_pow,←t]
  field_simp [L.diagUnit]

theorem turns (L : LatticeMap) (a : Period) (z : Pair) :
    let u := turn L a z
    (diag 1 u)ᴴ * diag 1 u = 1 ∧
    (diag (u⁻¹^2) (u^2))ᴴ * diag (u⁻¹^2) (u^2) = 1 := by
  have h : ‖turn L a z‖=1 := rotationUnit _ _
  exact ⟨diagUnit (norm_one (α:=ℂ)) h,
    diagUnit (by simp [norm_pow,h]) (by simp [norm_pow,h])⟩

end
end KSSmooth