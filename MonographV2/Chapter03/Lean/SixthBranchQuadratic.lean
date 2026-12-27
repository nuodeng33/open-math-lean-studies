import SixthBranchNatural
import SixthBranchParity
import SixthBranchPolynomial
import Mathlib.Algebra.QuadraticAlgebra.Defs

/-! Universal polynomial over the eleven variables and Z. An auxiliary
quadratic algebra computes both coefficients of 1 and o with o²=V.
The sign identity selects a single coefficient on each actual row. -/
namespace MF25.ReflectionSixthPacket.Source
open MultiplicationBudget MultiplicationBudget.BRowBridge Lift Lift.Poly
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 32000
variable {K E A : Type} [Field K] [CharZero K] [Field E] [CharZero E] [CommRing A]

def readAux (V : A) (φ : A →+* E) (o : E) (sq : o^2=φ V) :
    QuadraticAlgebra A V 0 →+* E where
  toFun z := φ z.re + o*φ z.im
  map_zero' := by simp
  map_one' := by
    change φ 1+o*φ 0=1
    rw [map_one,map_zero,mul_zero,add_zero]
  map_add' := by intro x y;simp;ring
  map_mul' := by
    intro x y
    simp [←sq]
    ring

variable [Algebra ℚ A]

def labels (m : AffineB.Labels A) (Z o w : A) : AffineB.Labels A :=
  fun i => if i.val%2=0 then Z^((32-i.val)/2)*m i
    else o*w*Z^((29-i.val)/2)*m i

def inputs (x : Column A) (o : A) : RowInput A :=
  ⟨x 0,x 1*o,x 2,1,o,0,x 6,0,x 8+algebraMap ℚ A (2/27),x 3,x 9*o⟩

def generic (m : AffineB.Labels A) (x : Column A) (Z o : A) :=
  equations (NormalB.target (labels m Z o (x 10))) (inputs x o) (x 5) (o*x 7)

theorem generic_value [Nontrivial A] (φ : A →+* E) (m : AffineB.Labels A)
    (x : Column A) (Z o : A) (i : Fin 11) :
    φ (generic m x Z o i)=core (φ ∘ m) (φ Z) (φ ∘ x) (φ o) i := by
  let f : A →ₐ[ℚ] E := {φ with commutes' := φ.map_rat_algebraMap}
  have a : φ ∘ labels m Z o (x 10)=weights (φ ∘ m) (φ Z) (φ o) (φ (x 10)) := by
    funext j
    unfold labels weights
    simp only [Function.comp_apply]
    split_ifs <;> simp
  have b : mapInput f (inputs x o)=blanks (φ ∘ x) (φ o) := by
    dsimp only [inputs,mapInput,blanks,Function.comp_apply]
    simp only [map_mul,map_zero,map_one,map_add,f.commutes]
    norm_num
    repeat' constructor
  have p := equations_map f (NormalB.target_top (labels m Z o (x 10))) (inputs x o)
    (x 5) (o*x 7) i
  rw [NormalB.target_map,b,map_mul] at p
  change equations (NormalB.target (φ ∘ labels m Z o (x 10))) (blanks (φ ∘ x) (φ o))
    (φ (x 5)) (φ o*φ (x 7)) i=φ (generic m x Z o i) at p
  rw [a] at p
  exact p.symm

open MvPolynomial
abbrev B (K : Type) [Field K] := MvPolynomial (Fin 12) K
abbrev Q (K : Type) [Field K] := QuadraticAlgebra (B K) (X 4) 0

def liftC := algebraMap (B K) (Q K)
def qO : Q K := ⟨0,1⟩

def both (m : AffineB.Labels K) : Column (Q K) :=
  generic ((liftC.comp C) ∘ m) (liftC ∘ X ∘ Fin.castSucc) (liftC (X 11)) qO

def polynomial (m : AffineB.Labels K) : Block K := fun i =>
  if i.val=5 ∨ i.val=8 then (both m i).re else (both m i).im

omit [CharZero K] [CharZero E] in
theorem read_C (φ : B K →+* E) (o : E) (sq : o^2=φ (X 4)) (t : B K) :
    readAux (X 4) φ o sq (liftC t)=φ t := by
  change φ t+o*φ 0=_
  rw [map_zero,mul_zero,add_zero]

omit [CharZero K] [CharZero E] in
theorem read_o (φ : B K →+* E) (o : E) (sq : o^2=φ (X 4)) :
    readAux (X 4) φ o sq qO=o := by
  change φ 0+o*φ 1=_
  rw [map_zero,map_one,mul_one,zero_add]

theorem both_value (γ : K →+* E) (m : AffineB.Labels K)
    (x : Column E) (Z o : E) (sq : o^2=x 4) (i : Fin 11) :
    let f := eval₂Hom γ (fill x Z)
    f (both m i).re + o*f (both m i).im=core (γ ∘ m) Z x o i := by
  let f := eval₂Hom γ (fill x Z)
  have h : o^2=f (X 4) := by unfold f;rw [eval₂Hom_X'];exact sq
  let φ := readAux (X 4) f o h
  have a : φ ∘ ((liftC.comp C) ∘ m)=γ ∘ m := by
    funext j
    change readAux (X 4) f o h (liftC (C (m j)))=_
    rw [read_C]
    exact eval₂Hom_C _ _ _
  have b : φ ∘ (liftC ∘ X ∘ Fin.castSucc)=x := by
    funext j
    change readAux (X 4) f o h (liftC (X j.castSucc))=_
    rw [read_C]
    unfold f
    rw [eval₂Hom_X',fill,Fin.lastCases_castSucc]
  have z : φ (liftC (X 11))=Z := by
    unfold φ
    rw [read_C]
    unfold f
    rw [eval₂Hom_X']
    rfl
  have r : φ qO=o := read_o f o h
  change φ (both m i)=_
  rw [both,generic_value,a,b,z,r]

def factor (i : Fin 11) (o : E) := if i.val=5 ∨ i.val=8 then (1:E) else o

theorem polynomial_value (γ : K →+* E) (m : AffineB.Labels K)
    (x : Column E) (Z o : E) (sq : o^2=x 4) (i : Fin 11) :
    core (γ ∘ m) Z x o i=factor i o*atPoint (polynomial m) γ x Z i := by
  have a := both_value γ m x Z o sq i
  have b := both_value γ m x Z (-o) (by rw [neg_sq,sq]) i
  dsimp only at a b
  rw [sign_core] at b
  unfold sign at b
  unfold atPoint polynomial factor
  split_ifs with h
  · rw [ite_eq_left h,one_mul] at b
    rw [one_mul]
    linear_combination -(a+b)/2
  · rw [ite_eq_right h,neg_one_mul] at b
    linear_combination (b-a)/2

#print axioms generic_value
#print axioms both_value
#print axioms polynomial_value
end
end MF25.ReflectionSixthPacket.Source
