import KSFullKoszul
namespace KSKoszul
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

abbrev Both (M : Type*) := Box (Box M)

/-- Product complex K(f) ⊗ K(g), shifted by -2. On the outer
indices 0,1,2,3 the vertical signs are +,-,-,+ before the two
single shifts. -/
def product (f g : R × R) (x : Both M) : Both M :=
  ![-D g (x 0), -(f.2 • x 0) + D g (x 1),
    f.1 • x 0 + D g (x 2), f.1 • x 1 + f.2 • x 2 - D g (x 3)]

theorem productSquare (f g : R × R) (x : Both M) :
    product f g (product f g x) = 0 := by
  have hn (x : Box M) : D g (-x) = -D g x := by
    rw [←neg_one_smul R x,scaleD,neg_one_smul]
  funext i
  fin_cases i <;> simp [product,differential,plusD,minusD,scaleD,hn,smul_add]
  rw [smul_comm f.2 f.1]
  abel

theorem productAdd (f g : R × R) (x y : Both M) :
    product f g (x+y) = product f g x + product f g y := by
  funext i
  fin_cases i <;> simp [product,smul_add,plusD] <;> abel

theorem productSub (f g : R × R) (x y : Both M) :
    product f g (x-y) = product f g x - product f g y := by
  funext i
  fin_cases i <;> simp [product,smul_sub,minusD] <;> abel

def forgetG (x : Both M) : Box M := fun i => x i 0
def forgetF (x : Both M) : Box M := x 0
def addG (x : Box M) : Both M := fun i => bottom (x i)
def addF (x : Box M) : Both M := bottom x

theorem badd (x y : M) : bottom (x+y) = bottom x + bottom y := by
  funext i
  fin_cases i <;> simp [bottom]

theorem bsub (x y : M) : bottom (x-y) = bottom x - bottom y := by
  funext i
  fin_cases i <;> simp [bottom]

theorem bscale (x : M) (t : R) : bottom (t • x) = t • bottom x := by
  funext i
  fin_cases i <;> simp [bottom]

theorem bneg (x : M) : bottom (-x) = -bottom x := by
  funext i
  fin_cases i <;> simp [bottom]

theorem forgetGChain (f g : R × R) (x : Both M) :
    D f (forgetG x) + forgetG (product f g x) = 0 := by
  funext i
  fin_cases i <;> simp [forgetG,product,D]

theorem forgetFChain (f g : R × R) (x : Both M) :
    D g (forgetF x) + forgetF (product f g x) = 0 := by
  simp [forgetF,product]

theorem addGChain (f g : R × R) (x : Box M) :
    product f g (addG x) + addG (D f x) = 0 := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [addG,product,D,bottom]

theorem addFChain (f g : R × R) (x : Box M) :
    product f g (addF x) + addF (D g x) = 0 := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [addF,product,D,bottom]
  abel

omit [AddCommGroup M] in
theorem forgetBoth (x : Both M) : forgetG x 0 = forgetF x 0 := rfl

theorem addBoth (x : M) : addG (bottom x) = addF (bottom x) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [addG,addF,bottom]

end KSKoszul
