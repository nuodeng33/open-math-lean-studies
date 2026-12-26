module

public import NormalB.Main

/-! The ordered degree-eight quadratic shifts form a polynomial chart after centering. -/
@[expose] public section
namespace MultiplicationBudget.AffineB
open Polynomial OrderedB NormalB
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 1800000

abbrev Low (K : Type) := Three K
def low {K : Type} [Field K] : Low K →ₗ[K] K[X] := third 0

structure OctInput (K : Type) where
  a : K
  b : K
  c : K

structure OctHead (K : Type) where
  A : K
  B : K
  G : K

variable {K : Type} [Field K]

def head (o : OctInput K) : OctHead K :=
  ⟨2*o.a+1,o.b+o.c,o.a*(o.b+o.c)+o.c⟩

def build (u : OctHead K) : OctInput K :=
  let a := (u.A-1)/2
  let c := u.G-a*u.B
  ⟨a,u.B-c,c⟩

lemma rebuild [CharZero K] (o : OctInput K) : build (head o) = o := by
  cases o
  apply (OctInput.mk.injEq ..).mpr
  simp only [head]
  refine ⟨?_,?_,?_⟩ <;> ring

lemma reread [CharZero K] (u : OctHead K) : head (build u) = u := by
  cases u
  apply (OctHead.mk.injEq ..).mpr
  simp only [build]
  refine ⟨?_,?_,?_⟩ <;> ring

def octRaw (o : OctInput K) : K[X] :=
  (X^4+lin2 o.b (o.a+1))*(X^4+lin2 o.c o.a)

def tail (o : OctInput K) : Low K :=
  ((0,o.b*o.c),(o.a+1)*o.a)

def crown (u : OctHead K) : K[X] :=
  X^8 + C u.A*X^6 + C u.B*X^5 + C u.G*X^3

lemma low_eval (x y z : K) : low ((x,y),z) = lin4 x y z := by
  simp [low,third,second,first,join_apply,smul_eq_C_mul,quartic,lin4,lin2]

lemma oct_eq (o : OctInput K) :
    octRaw o = crown (head o) + low (tail o) := by
  rw [tail,low_eval]
  simp only [octRaw,crown,head,lin4,lin2,map_add,map_mul,map_zero,map_ofNat,map_one]
  ring

end
end MultiplicationBudget.AffineB
