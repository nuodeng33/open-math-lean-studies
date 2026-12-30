import KSFullSigmaLine

namespace KSDegree
open Complex KSSeed
noncomputable section

def X : Period := ((1,0),(0,0))
def XI : Period := ((0,1),(0,0))
def Y : Period := ((0,0),(1,0))
def YI : Period := ((0,0),(0,1))

namespace Line
variable (L U : Line)

def dx := L.D X XI
def dy := L.D Y YI

def ratio : Line where
  F a z := L.F a z/U.F a z
  unit a z := div_ne_zero (L.unit _ _) (U.unit _ _)
  cont a := (L.cont a).div (U.cont a) (U.unit a)
  add a b z := by rw [L.add,U.add];ring

def product : Line where
  F a z := L.F a z*U.F a z
  unit a z := mul_ne_zero (L.unit _ _) (U.unit _ _)
  cont a := (L.cont a).mul (U.cont a)
  add a b z := by rw [L.add,U.add];ring

def translated (u : Pair) : Line where
  F a z := L.F a (z+u)
  unit a z := L.unit a _
  cont a := (L.cont a).comp (continuous_id.add continuous_const)
  add a b z := by rw [L.add,add_right_comm]

def pull (M : LatticeMap) : Line where
  F a z := L.F (M.indices a) (M.matrix z)
  unit a z := L.unit _ _
  cont a := (L.cont _).comp M.matrix.continuous
  add a b z := by rw [map_add,map_add,M.preserves,L.add]

theorem ratioD (a b : Period) :
    (L.ratio U).D a b = L.D a b-U.D a b := by
  have p (a : Period) (x : Pair) :
      Complex.exp (L.logF a x-U.logF a x) = (L.ratio U).F a x := by
    rw [Complex.exp_sub,L.expLog,U.expLog];rfl
  apply cancelD
  rw [Int.cast_sub,mul_sub,
    ←(L.ratio U).direction a b ((L.logCont a).sub (U.logCont a))
       ((L.logCont b).sub (U.logCont b)) (p a) (p b) 0,
    ←L.crossD a b 0,←U.crossD a b 0]
  simp only [cross,Pi.sub_apply]
  abel

theorem productD (a b : Period) :
    (L.product U).D a b = L.D a b+U.D a b := by
  have p (a : Period) (x : Pair) :
      Complex.exp (L.logF a x+U.logF a x) = (L.product U).F a x := by
    rw [Complex.exp_add,L.expLog,U.expLog];rfl
  apply cancelD
  rw [Int.cast_add,mul_add,
    ←(L.product U).direction a b ((L.logCont a).add (U.logCont a))
        ((L.logCont b).add (U.logCont b)) (p a) (p b) 0,
    ←L.crossD a b 0,←U.crossD a b 0]
  simp only [cross,Pi.add_apply]
  abel

theorem translatedD (u : Pair) (a b : Period) :
    (L.translated u).D a b = L.D a b := by
  have g (j : Period) : Continuous (fun z => L.logF j (z+u)) :=
    (L.logCont j).comp (continuous_id.add continuous_const)
  apply cancelD
  rw [←(L.translated u).direction a b (g a) (g b)
       (fun _ => L.expLog _ _) (fun _ => L.expLog _ _) 0,←L.crossD a b u]
  simp only [cross,zero_add,add_comm u]

theorem pullD (M : LatticeMap) (a b : Period) :
    (L.pull M).D a b = L.D (M.indices a) (M.indices b) := by
  have g (j : Period) : Continuous (fun z => L.logF (M.indices j) (M.matrix z)) :=
    (L.logCont _).comp M.matrix.continuous
  apply cancelD
  rw [←(L.pull M).direction a b (g a) (g b) (fun _ => L.expLog _ _) (fun _ => L.expLog _ _) 0,
      ←L.crossD (M.indices a) (M.indices b) 0]
  simp only [cross,zero_add,map_zero,M.preserves]

end Line
end
end KSDegree