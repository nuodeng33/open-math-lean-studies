import KSFullSmoothFlux

namespace KSSmooth
open Complex KSSeed
open scoped Matrix ContDiff
noncomputable section

def diff (f : Pair → R2) (x v : Pair) : R2 :=
  Matrix.of fun i j => fderiv ℝ (fun z => f z i j) x v

def transition (L : LatticeMap) (p q : ℤ) (a : Period) (x : Pair) :=
  diag (chi L p a x) (chi L q a x)

def potential (L : LatticeMap) (p q : ℤ) (u x : Pair) :=
  diag (eta L p x u) (eta L q x u)

def curvature (A : Pair → Pair → R2) (x u v : Pair) :=
  diff (A v) x u - diff (A u) x v + (A u x*A v x - A v x*A u x)

theorem scalePlus (u v w r : ℂ) :
    diag u v + diag w r = diag (u+w) (v+r) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag]

theorem scaleMinus (u v w r : ℂ) :
    diag u v - diag w r = diag (u-w) (v-r) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag]

theorem scaleNeg (u v : ℂ) : -diag u v = diag (-u) (-v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag]

theorem diagDiff (f g : Pair → ℂ) (x u : Pair) :
    diff (fun z => diag (f z) (g z)) x u =
      diag (fderiv ℝ f x u) (fderiv ℝ g x u) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diff,diag]

theorem potentialSkew (L : LatticeMap) (p q : ℤ) (x v : Pair) :
    (potential L p q v x)ᴴ = -potential L p q v x := by
  rw [potential,diagStar,scaleNeg,etaAnti,etaAnti]

theorem transitionLaw (L : LatticeMap) (p q : ℤ) (a : Period) (x v : Pair) :
    diff (transition L p q a) x v +
    potential L p q v (x+displacement a)*transition L p q a x =
    transition L p q a x*potential L p q v x := by
  unfold transition potential
  rw [diagDiff,diagProd,diagProd,scalePlus,gaugeLaw,gaugeLaw]

theorem principal (L : LatticeMap) (p q : ℤ) (x u v : Pair) :
    curvature (potential L p q) x u v = diag (flux L p x u v) (flux L q x u v) := by
  unfold curvature potential
  rw [diagDiff,diagDiff,diagProd,diagProd,scaleMinus,
    mul_comm (eta L p x u),mul_comm (eta L q x u),sub_self,add_zero]
  rfl

theorem pictureU (L : LatticeMap) (a : Period) (z : Pair) :
    transition L 0 1 a z = diag 1 (turn L a z) := by
  rw [transition,chiOne]
  simp [chi,eta]

theorem pictureV (L : LatticeMap) (a : Period) (z : Pair) :
    transition L (-2) 2 a z = diag ((turn L a z)⁻¹^2) ((turn L a z)^2) := by
  rw [transition,(chiTwo _ _ _).1,(chiTwo _ _ _).2]

theorem cocycle {T H : Period → Pair → R2} {G : Pair → R2} (h : Action T) (s : ∀ a z,
     T a z * G z = G (z+displacement a) * H a z)
    (nz : ∀ z, IsUnit (G z)) (a b : Period) (z : Pair) :
    H (a+b) z = H a (z+displacement b)*H b z := by
  apply (nz (z+displacement (a+b))).mul_left_cancel
  rw [←s,h.plus,mul_assoc,s,←mul_assoc,s,displace,add_comm (displacement a),←add_assoc,mul_assoc]

theorem flowU (L : LatticeMap) (a b : Period) (z : Pair) :
    transition L 0 1 (a+b) z =
      transition L 0 1 a (z+displacement b)*transition L 0 1 b z := by
  apply cocycle (T:=L.pull) (G:=gaugeU L) _ _ (workingU L)
  · exact ⟨L.pullZero,L.pullPlus,fun k => (stepAnalytic (L.indices k)).comp L.matrix.contDiff⟩
  intro c y
  rw [pictureU,unitaryU]

theorem flowV (L : LatticeMap) (a b : Period) (z : Pair) :
    transition L (-2) 2 (a+b) z =
      transition L (-2) 2 a (z+displacement b)*transition L (-2) 2 b z := by
  apply cocycle (T:=L.twist) (G:=gaugeV L) _ _ (workingV L)
  · exact ⟨L.twistZero,L.twistLaw,L.twistAnalytic⟩
  intro c y
  rw [pictureV,unitaryV]

end
end KSSmooth