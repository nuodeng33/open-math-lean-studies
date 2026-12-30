import KSFullResolve

namespace KSKoszul
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Exterior parity from degrees 0,1,1,2. -/
def parity (x : Box M) : Box M := ![x 0,-x 1,-x 2,x 3]

theorem parity2 (x : Box M) : parity (parity x) = x := by
  funext i
  fin_cases i <;> simp [parity]

theorem parityAdd (x y : Box M) : parity (x+y) = parity x + parity y := by
  funext i
  fin_cases i <;> simp [parity,add_comm]

theorem parityScale (r : R) (x : Box M) : parity (r • x) = r • parity x := by
  funext i
  fin_cases i <;> simp [parity]

theorem parityD (g : R × R) (x : Box M) : parity (D g x) = -D g (parity x) := by
  funext i
  fin_cases i <;> simp [parity,D]
  abel

/-- The internal Hom table has four columns, one for each basis
element of the domain. Top cohomological degree is column 0, row 3. -/
def homD (f g : R × R) (H : Both M) : Both M :=
  ![D g (H 0) + parity (f.2 • H 1 - f.1 • H 2), D g (H 1) + parity (f.1 • H 3),
    D g (H 2) + parity (f.2 • H 3), D g (H 3)]

def dualize (H : Both M) : Both M := ![parity (H 3),-H 2,H 1,parity (H 0)]
def restore (X : Both M) : Both M := ![parity (X 3),X 2,-X 1,parity (X 0)]

theorem roundTrip (H : Both M) : restore (dualize H) = H := by
  funext i
  fin_cases i <;> simp [restore,dualize,parity2]

theorem roundOther (X : Both M) : dualize (restore X) = X := by
  funext i
  fin_cases i <;> simp [restore,dualize,parity2]

theorem restoreAdd (X Y : Both M) : restore (X+Y) = restore X + restore Y := by
  funext i
  fin_cases i <;> simp [restore,parityAdd,add_comm]

theorem zeroDualize : dualize (0:Both M) = 0 := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [dualize,parity]

theorem matching (f g : R × R) (H : Both M) :
    dualize (homD f g H) = product f g (dualize H) := by
  funext i
  fin_cases i <;> simp [dualize,homD,product,parityD,parityAdd,parity2,
    parityScale,Dneg,smul_neg] <;> abel

theorem homSquare (f g : R × R) (H : Both M) :
    homD f g (homD f g H) = 0 := by
  have e : dualize (homD f g (homD f g H)) = dualize 0 := by
    rw [matching,matching,productSquare,zeroDualize]
  simpa only [roundTrip] using congrArg restore e

def slot (t : M) : Both M := ![bottom t,0,0,0]

theorem restoredSlot (t : M) : restore (bottom (bottom t)) = slot t := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [restore,slot,bottom,parity]

theorem dualSlot (t : M) : dualize (slot t) = bottom (bottom t) := by
  rw [←restoredSlot,roundOther]

theorem restoreChain (f g : R × R) (X : Both M) :
    restore (product f g X) = homD f g (restore X) := by
  have e := matching f g (restore X)
  rw [roundOther] at e
  rw [←e,roundTrip]

theorem homNormal {f g : R × R} (h : Sequence f g M) (H : Both M) (hc : homD f g H = 0) :
    ∃ B : Both M, ∃ t, H = homD f g B + slot t := by
  obtain ⟨X,t,hX⟩ := fromCycle h (dualize H)
    (by rw [←matching,hc,zeroDualize])
  refine ⟨restore X,t,?_⟩
  have e := congrArg restore hX
  rwa [roundTrip,restoreAdd,restoredSlot,restoreChain] at e

theorem homResidue (f g : R × R) (t : M) :
    (∃ H : Both M, homD f g H = slot t) ↔ combined f g t := by
  rw [←residue]
  constructor
  · rintro ⟨H,h⟩
    exact ⟨dualize H, by rw [←matching,h,dualSlot]⟩
  · rintro ⟨X,h⟩
    exact ⟨restore X, by rw [←restoreChain,h,restoredSlot]⟩

end KSKoszul
