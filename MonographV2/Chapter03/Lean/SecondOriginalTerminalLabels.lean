import SecondOriginalTerminalPrime

/-! The two pure columns in the terminal equations. The unscaled
coefficient d stays free and is distinct from each of the labels. -/
namespace MultiplicationBudget.PencilTwist.Terminal
open MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000

def topSlot (swap : Bool) : Fin 31 := if swap then 29 else 30
def midSlot (swap : Bool) : Fin 31 := if swap then 25 else 26
def nextSlot (swap : Bool) : Fin 31 := if swap then 21 else 22
def lowSlot (swap : Bool) : Fin 31 := if swap then 17 else 18

variable {E : Type} [Field E]

def Q (y : Fin 31 → E) (swap : Bool) :=
  y (midSlot swap)-7*y (topSlot swap)*y 28/8

def w (y : Fin 31 → E) (swap : Bool) :=
  y (nextSlot swap)/2-3*y (topSlot swap)*y 24/8

def v (y : Fin 31 → E) (swap : Bool) :=
  let Y := y (topSlot swap)
  let q := y (midSlot swap)
  let k := y (nextSlot swap)
  let m := y 28
  let i := y 24;
  -7*Y*m^3/12 + 4*Y*m*i/3 - 5*Y*y 20/8 + 2*m^2*q/3 - m*k - 2*q*i/3

def W (y : Fin 31 → E) (s : Bool) (d : E) := w y s-Q y s*d
def V (y : Fin 31 → E) (s : Bool) (d : E) := v y s+2*w y s*d-Q y s*d^2+y (lowSlot s)

/-- The seventeen monomials surviving in either pure column after
setting a,b,f,g to zero. All retained label coefficients are included. -/
def pure (y : Fin 31 → E) (s : Bool) (x d : E) :=
  let Y := y (topSlot s)
  let q := y (midSlot s)
  let k := y (nextSlot s)
  let m := y 28
  let i := y 24
  7*x^2*Y*m/24 - x^2*q/3 + 7*x*Y*m*d/8 - 3*x*Y*i/8 - x*q*d + x*k/2 -
    7*Y*m^3/12 + 4*Y*m*i/3 + 7*Y*m*d^2/8 - 3*Y*i*d/4 - 5*Y*y 20/8 +
    2*m^2*q/3 - m*k - 2*q*i/3 - q*d^2 + k*d + y (lowSlot s)

variable [CharZero E]

theorem pure_shape (y : Fin 31 → E) (s : Bool) (x d : E) :
    pure y s x d= -Q y s*x^2/3+W y s d*x+V y s d := by
  simp only [pure,W,V,w,v,Q]
  ring

theorem leading_ne {y : Fin 31 → E} (hy : AlgebraicIndependent ℚ y) (s : Bool) : Q y s ≠ 0 := by
  let p : MvPolynomial (Fin 31) ℚ := MvPolynomial.X (midSlot s) -
    MvPolynomial.C (7/8)*MvPolynomial.X (topSlot s)*MvPolynomial.X 28
  intro hz
  have h : MvPolynomial.aeval y p=0 := by
    simp only [p,map_sub,map_mul,MvPolynomial.aeval_X,MvPolynomial.aeval_C]
    norm_num
    unfold Q at hz
    linear_combination hz
  have he : p=0 := algebraicIndependent_iff.mp hy p h
  have h1 := congrArg (MvPolynomial.aeval (fun _ : Fin 31 => (1:ℚ))) he
  norm_num [p] at h1

theorem coefficients_over_labels {y : Fin 31 → E} (hy : AlgebraicIndependent ℚ y) (s : Bool) :
    ∃ A B C D : generated (away y (lowSlot s)), A≠0 ∧
      (A:E)=Q y s ∧ (B:E)=w y s ∧ (C:E)=v y s ∧ (D:E)=2*w y s := by
  let j := lowSlot s
  let F := generated (away y j)
  let φ := F.val
  let z : Fin 31 → F := fun i => if h : i≠j then inside (away y j) ⟨i,h⟩ else 0
  have e (i : Fin 31) (hi : i≠j) : φ (z i) = y i := by
    rw [show z i = inside (away y j) ⟨i,hi⟩ by simp [z,hi]]
    rfl
  have h0 := e (topSlot s) (by unfold j; cases s <;> decide)
  have h1 := e (midSlot s) (by unfold j; cases s <;> decide)
  have h2 := e (nextSlot s) (by unfold j; cases s <;> decide)
  have h3 := e 28 (by unfold j; cases s <;> decide)
  have h4 := e 24 (by unfold j; cases s <;> decide)
  have h5 := e 20 (by unfold j; cases s <;> decide)
  have hQ : φ (Q z s)=Q y s := by
    simp only [Q,map_sub,map_div₀,map_mul,map_ofNat,h0,h1,h3]
  have hw : φ (w z s)=w y s := by
    simp only [w,map_sub,map_div₀,map_mul,map_ofNat,h0,h2,h4]
  have hv : φ (v z s)=v y s := by
    simp only [v,map_sub,map_div₀,map_mul,map_pow,map_ofNat,map_add,map_neg,h0,h1,h2,h3,h4,h5]
  refine ⟨Q z s,w z s,v z s,2*w z s,?_,hQ,hw,hv,?_⟩
  · intro h
    exact leading_ne hy s (by rw [←hQ,h,map_zero])
  · change φ (2*w z s)=2*w y s
    rw [map_mul,map_ofNat,hw]

#print axioms pure_shape
#print axioms leading_ne
#print axioms coefficients_over_labels
end
end MultiplicationBudget.PencilTwist.Terminal
