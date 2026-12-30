import KSFullOuterFinal

namespace KSHeight
open KSSeed KSOuter KSDegree Finset
open scoped Matrix Manifold ContDiff
noncomputable section

def real : Period := ((-1,0),(1,0))
def imag : Period := ((0,-1),(0,1))
def test (L : Line) := L.D real imag
def ray (x : Pair) (z : ℂ) := x+(-z,z)

theorem realRay (x : Pair) (z : ℂ) : ray x (z+1) = ray x z + displacement real := by
  apply Prod.ext <;> simp [ray,real,displacement] <;> ring

theorem imagRay (x : Pair) (z : ℂ) :
    ray x (z+Complex.I) = ray x z + displacement imag := by
  apply Prod.ext <;> simp [ray,imag,displacement] <;> ring

def direction {L : Line} {f : Pair → ℂ} (h : Scalar L f) (x : Pair) :
    Section (test L) (f ∘ ray x) where
  entire := h.entire.comp (by unfold ray;fun_prop)
  A z := L.logF real (ray x z)
  B z := L.logF imag (ray x z)
  ac := (L.logCont real).comp (by unfold ray;fun_prop)
  bc := (L.logCont imag).comp (by unfold ray;fun_prop)
  real z := by rw [Function.comp_apply,realRay,h.motion,L.expLog,Function.comp_apply]
  imag z := by rw [Function.comp_apply,imagRay,h.motion,L.expLog,Function.comp_apply]
  degree z := by rw [realRay,imagRay];exact L.crossD real imag (ray x z)

theorem positive {L : Line} {f : Pair → ℂ} (h : Scalar L f) (x : Pair) (hx : f x ≠ 0) :
    0 ≤ test L :=
  nonnegative (direction h x) ⟨0,by rw [Function.comp_apply,ray,neg_zero,show ((0,0):Pair) = 0 from rfl,add_zero];exact hx⟩

theorem delta (j : Bool) (r : ℤ) :
    (detLine (mid j)).D (r • real) (r • imag) = -(r^2) := by
  rw [normIndex]
  cases j <;>
    simp [mid,change,integerShear,KSSeed.act,middle,real,imag,pairIndex] <;> ring

def reparam (L : Line) (r : ℤ) (v : Pair) : Line where
  F a z := L.F (r • a) ((r:ℂ) • z+v)
  unit _ _ := L.unit _ _
  cont a := (L.cont _).comp (by fun_prop)
  add a b x := by
    have t : (r:ℂ) • displacement b = displacement (r • b) := by
      change (r:ℂ) • periods b = periods (r • b)
      rw [map_zsmul,Int.cast_smul_eq_zsmul]
    rw [smul_add,smul_add,t,add_right_comm _ (displacement _),L.add]

theorem paramIndex (L : Line) (r : ℤ) (v : Pair) :
    test (reparam L r v) = L.D (r • real) (r • imag) := by
  let g (a : Period) (z : Pair) := L.logF (r • a) ((r:ℂ) • z+v)
  have c (a : Period) : Continuous (g a) := (L.logCont _).comp (by fun_prop)
  have p (a : Period) (z : Pair) : Complex.exp (g a z) = (reparam L r v).F a z :=
    L.expLog _ _
  have t (a : Period) : (r:ℂ) • displacement a = displacement (r • a) := by
    change (r:ℂ) • periods a = periods (r • a)
    rw [map_zsmul,Int.cast_smul_eq_zsmul]
  apply Line.cancelD
  rw [test,←(reparam L r v).direction real imag (c _) (c _) (p _) (p _) 0,
      ←L.crossD (r • real) (r • imag) v]
  simp only [Line.cross,g,zero_add,smul_zero,t,add_comm v]

end
end KSHeight