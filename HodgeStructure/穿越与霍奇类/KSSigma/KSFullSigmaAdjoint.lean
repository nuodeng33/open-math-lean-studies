import KSFullSigmaSlope

namespace KSDegree
open Complex KSSeed
open scoped Matrix
noncomputable section

def back (x : Pair) : Pair := ((1-I)*x.1,2*x.2)

def backIndices : Period →+ Period where
  toFun p := (act (1,-1) p.1,act (2,0) p.2)
  map_zero' := by simp
  map_add' := by intro a b; simp

theorem backPeriod (a : Period) : back (displacement a) = displacement (backIndices a) := by
  change ((1-I)*toC a.1,2*toC a.2) = (toC (act (1,-1) a.1),toC (act (2,0) a.2))
  rw [actVal,actVal]
  norm_num [toC,sub_eq_add_neg]

theorem multiplied (x : Pair) : lambda (back x) = (4:ℂ) • x := by
  apply Prod.ext <;> apply Complex.ext <;>
    simp [lambda,back,Complex.mul_re,Complex.mul_im] <;> ring

theorem timesBack (a : Period) : indexLambda (backIndices a) = (4:ℕ) • a := by
  apply displacementInjective
  rw [←linearLambda,←backPeriod,multiplied,repeatPeriod]
  norm_num

theorem BackX : backIndices X = X+(-XI) ∧ backIndices XI = X+XI := by decide
theorem BackY : backIndices Y = Y+Y ∧ backIndices YI = YI+YI := by decide

def backLine (L : Line) : Line where
  F a z := L.F (backIndices a) (back z)
  unit _ _ := L.unit _ _
  cont a := (L.cont _).comp (by unfold back;fun_prop)
  add a b z := by
    have q : back (z+displacement b) = back z+displacement (backIndices b) := by
      rw [←backPeriod]
      apply Prod.ext <;> simp [back,mul_add]
    rw [map_add,q,L.add]

theorem backD (L : Line) (a b : Period) :
    (backLine L).D a b = L.D (backIndices a) (backIndices b) := by
  have g (j : Period) : Continuous (fun z => L.logF (backIndices j) (back z)) :=
    (L.logCont _).comp (by unfold back;fun_prop)
  apply Line.cancelD
  rw [←(backLine L).direction a b (g a) (g b) (fun _ => L.expLog _ _) (fun _ => L.expLog _ _) 0,
      ←L.crossD (backIndices a) (backIndices b) 0]
  have h : back 0 = 0 := by simp [back]
  simp only [Line.cross,zero_add,h,backPeriod]

theorem backDegrees (L : Line) :
    (backLine L).dx = 2*L.dx ∧ (backLine L).dy = 4*L.dy := by
  rw [Line.dx,Line.dy,Line.dx,Line.dy,backD,backD,BackX.1,BackX.2,BackY.1,BackY.2]
  simp only [Line.addD,Line.addRight,Line.negD,Line.zeroD,L.skew XI X]
  omega

theorem repeatedD (L : Line) (n : ℕ) (a b : Period) :
    L.D (n • a) b = n*L.D a b := by
  induction n with
  | zero =>
    have p := L.addD 0 0 b
    simp only [zero_add] at p
    rw [zero_smul,Nat.cast_zero,zero_mul]
    omega
  | succ n h =>
    rw [succ_nsmul,L.addD,h,Nat.cast_succ]
    ring

theorem timesD (L : Line) (n : ℕ) (hn : 0<n) (a b : Period) :
    (L.pull (times n hn)).D a b = (n:ℤ)^2*L.D a b := by
  rw [Line.pullD]
  change L.D (n • a) (n • b) = _
  rw [repeatedD,L.skew a,repeatedD,L.skew b a]
  ring

theorem actsBack (j : Bool) (n : ℕ) (hn : 0<n) (a : Period) (x : Pair) :
    (U j (4*n) (by omega)).pull a x =
      (doubled (mid j)).pull (n • backIndices a) ((n:ℂ) • back x) := by
  rw [pullAct,map_nsmul,timesBack,U,timesPull]
  have e : lambda ((n:ℂ) • back x) = ((4*n:ℕ):ℂ) • x := by
    have p : lambda ((n:ℂ) • back x) = (n:ℂ) • lambda (back x) := by
      apply Prod.ext <;> simp [lambda] <;> ring
    rw [p,multiplied,smul_smul]
    push_cast
    rw [mul_comm]
  rw [e,←mul_smul,mul_comm n]

end
end KSDegree