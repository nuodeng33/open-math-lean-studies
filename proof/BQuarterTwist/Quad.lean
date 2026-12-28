module
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
@[expose] public section
namespace MF25.BQuarterTwist

/-- Four readout components in order 00,10,01,11. -/
structure Quad (R : Type*) where
  a : R
  b : R
  c : R
  d : R

namespace Quad

variable {R : Type*} [CommRing R]

def add (x y : Quad R) : Quad R :=
  ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩

/-- Original double square-zero multiplication. -/
def originalMul (x y : Quad R) : Quad R :=
  ⟨x.a*y.a,x.a*y.b+x.b*y.a,x.a*y.c+x.c*y.a,
    x.a*y.d+x.c*y.b+x.b*y.c+x.d*y.a⟩

/-- Rational twist multiplication in mean and anti-pair coordinates. -/
def twistedMul (x y : Quad R) : Quad R :=
  ⟨x.a*y.a,x.a*y.b+x.b*y.a,x.a*y.c+x.c*y.a,
    x.a*y.d+2*x.b*y.b-4*x.c*y.c+x.d*y.a⟩

def split (z : R) (x : Quad R) : Quad R := ⟨x.a,x.b+z*x.c,x.b-z*x.c,x.d⟩

theorem split_add (z : R) (x y : Quad R) : split z (add x y)=add (split z x) (split z y) := by
  cases x; cases y; simp [split,add]; constructor <;> ring

theorem split_mul (z : R) (hz : z^2=2) (x y : Quad R) :
    split z (twistedMul x y)=originalMul (split z x) (split z y) := by
  cases x with
  | mk a b c d =>
    cases y with
    | mk e f g h =>
      simp only [split,twistedMul,originalMul,Quad.mk.injEq,true_and]
      refine ⟨by ring,by ring,?_⟩
      linear_combination 2*c*g*hz

section Field
variable {F : Type*} [Field F] [CharZero F]

def unsplit (z : F) (x : Quad F) : Quad F :=
  ⟨x.a,(x.b+x.c)/2,(x.b-x.c)/(2*z),x.d⟩

theorem split_unsplit (z : F) (hz : z≠0) (x : Quad F) : split z (unsplit z x)=x := by
  cases x
  simp only [split,unsplit,Quad.mk.injEq,true_and,and_true]
  constructor <;> field_simp <;> ring

theorem unsplit_split (z : F) (hz : z≠0) (x : Quad F) : unsplit z (split z x)=x := by
  cases x
  simp only [split,unsplit,Quad.mk.injEq,true_and,and_true]
  constructor <;> field_simp <;> ring

def splitEquiv (z : F) (hz : z≠0) : Quad F ≃ Quad F :=
  ⟨split z,unsplit z,unsplit_split z hz,split_unsplit z hz⟩

end Field
end Quad
end MF25.BQuarterTwist
