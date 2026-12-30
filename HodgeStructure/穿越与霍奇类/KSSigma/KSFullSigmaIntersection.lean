import KSFullSigmaInvariant

namespace KSDegree
open Complex KSSeed
open scoped Matrix
noncomputable section

def pf (L : Line) : ℤ := L.dx*L.dy-L.D X Y*L.D XI YI+L.D X YI*L.D XI Y

def mixed (L R : Line) : ℤ :=
  L.dx*R.dy+R.dx*L.dy-L.D X Y*R.D XI YI-R.D X Y*L.D XI YI+
    L.D X YI*R.D XI Y+R.D X YI*L.D XI Y

theorem quadratic (L R : Line) : pf (L.product R) = pf L+mixed L R+pf R := by
  simp only [pf,mixed,Line.dx,Line.dy,Line.productD]
  ring

def hermitian (L : Line) : R2 :=
  !![(L.dx:ℂ), (L.D X YI:ℂ) + (L.D X Y:ℂ)*I;
     (L.D X YI:ℂ)-(L.D X Y:ℂ)*I, L.dy]

def lower (j : Bool) :=
  let W := detLine (mid j)
  zeroLine.ratio (W.product W)

def upper (j : Bool) :=
  let W := detLine (mid j)
  W.product W

theorem blocks (j : Bool) (a : Period) (x : Pair) (v : Column) :
    (mid j).twist a x *ᵥ ![v 0,0] = ![(lower j).F a x*v 0,0] ∧
    ((mid j).twist a x *ᵥ v) 1 = (upper j).F a x*v 1 := by
  rw [LatticeMap.firstLine,LatticeMap.lastLine]
  simp [upper,lower,detLine,Line.product,Line.ratio,zeroLine,pow_two]

theorem pure (j : Bool) :
    hermitian (detLine (before j)) = KSSeed.D j ∧ hermitian (upper j) = K j := by
  cases j <;> constructor <;> ext i k <;> fin_cases i <;> fin_cases k <;>
    norm_num [hermitian,Line.dx,Line.dy,upper,Line.productD,normIndex,
      before,mid,change,integerShear,act,initial,middle,X,XI,Y,YI,pairIndex,
      KSSeed.D,K,signB,Complex.star_def] <;> first | ring1 | linear_combination 2*Complex.I_sq

theorem zeroSum (j : Bool) (a b : Period) :
    (lower j).D a b = -(upper j).D a b := by
  rw [lower,upper]
  simp only [Line.ratioD,zeroClass,zero_sub]

theorem top (j : Bool) :
    pf (detLine (before j)) = -1 ∧ pf (upper j) = -8 ∧ pf (lower j) = -8 ∧
      mixed (lower j) (upper j) = 16 := by
  have u : pf (upper j) = -8 := by
    cases j <;>
      norm_num [pf,Line.dx,Line.dy,upper,Line.productD,normIndex,
        mid,change,integerShear,act,middle,X,XI,Y,YI,pairIndex]
  refine ⟨?_,u,?_,?_⟩
  · cases j <;>
      norm_num [pf,Line.dx,Line.dy,normIndex,before,change,integerShear,act,
        initial,X,XI,Y,YI,pairIndex]
  · simp only [pf,Line.dx,Line.dy,zeroSum] at *
    linear_combination u
  simp only [pf,mixed,Line.dx,Line.dy,zeroSum] at *
  linear_combination -2*u

end
end KSDegree