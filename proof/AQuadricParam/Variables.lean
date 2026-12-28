module

public import AQuadric.Potential
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Rat.Cast.CharZero

/-! The actual finite label space: κ,a,b; the fifteen free S labels
0 through 14; the sixteen R labels 0 through 15. -/
@[expose] public section
namespace MultiplicationBudget.AQuadricParam
open scoped Classical
noncomputable section

abbrev Label := Fin 3 ⊕ (Fin 15 ⊕ Fin 16)
abbrev Parameters := MvPolynomial Label ℚ

def kP : Parameters := MvPolynomial.X (.inl 0)
def aP : Parameters := MvPolynomial.X (.inl 1)
def bP : Parameters := MvPolynomial.X (.inl 2)
def sP (i : Fin 15) : Parameters := MvPolynomial.X (.inr (.inl i))
def rP (i : Fin 16) : Parameters := MvPolynomial.X (.inr (.inr i))
def invP (n : ℕ) : Parameters := MvPolynomial.C ((n : ℚ)⁻¹)

variable {K : Type*} [Field K] [CharZero K]

def value (d : AQuadric.Input K) : Label → K :=
  Sum.elim (fun i => if i.val = 0 then d.κ else if i.val = 1 then d.a else d.b)
    (Sum.elim (fun i => d.S i.val) (fun i => d.R i.val))

def specialize (d : AQuadric.Input K) : Parameters →+* K :=
  MvPolynomial.eval₂Hom (Rat.castHom K) (value d)

@[simp] theorem specialize_kP (d : AQuadric.Input K) : specialize d kP = d.κ := by
  simp [specialize,kP,value]

@[simp] theorem specialize_aP (d : AQuadric.Input K) : specialize d aP = d.a := by
  simp [specialize,aP,value]

@[simp] theorem specialize_bP (d : AQuadric.Input K) : specialize d bP = d.b := by
  simp [specialize,bP,value]

@[simp] theorem specialize_sP (d : AQuadric.Input K) (i : Fin 15) :
    specialize d (sP i) = d.S i.val := by
  simp [specialize,sP,value]

@[simp] theorem specialize_rP (d : AQuadric.Input K) (i : Fin 16) :
    specialize d (rP i) = d.R i.val := by
  simp [specialize,rP,value]

@[simp] theorem specialize_invP (d : AQuadric.Input K) (n : ℕ) :
    specialize d (invP n) = (n : K)⁻¹ := by
  simp [specialize,invP]

end
end MultiplicationBudget.AQuadricParam
