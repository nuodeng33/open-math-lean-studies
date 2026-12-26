import BRowScheme
import AffineB.Universal

/-! The ordered degree-eight quadratic shifts form a polynomial chart after centering. -/
namespace MultiplicationBudget.BOrderedRing
open Polynomial OrderedB NormalB
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 1800000

abbrev Low (K : Type) := Three K
def low {K : Type} [CommRing K] : Low K →ₗ[K] K[X] where
  toFun a := lin4 a.1.1 a.1.2 a.2
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,lin4,lin2,map_add]; ring
  map_smul' a x := by simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,lin4,lin2,smul_eq_C_mul,map_mul,RingHom.id_apply]; ring

structure OctInput (K : Type) where
  a : K
  b : K
  c : K

structure OctHead (K : Type) where
  A : K
  B : K
  G : K

variable {K : Type} [CommRing K]

def head (o : OctInput K) : OctHead K :=
  ⟨2*o.a+1,o.b+o.c,o.a*(o.b+o.c)+o.c⟩

def build [Algebra ℚ K] (u : OctHead K) : OctInput K :=
  let a := BRowBridge.half (u.A-1)
  let c := u.G-a*u.B
  ⟨a,u.B-c,c⟩

lemma rebuild [Algebra ℚ K] (o : OctInput K) : build (head o) = o := by
  have ha : BRowBridge.half (2*o.a+1-1)=o.a := by rw [show 2*o.a+1-1=2*o.a by ring,BRowBridge.half_two]
  cases o
  apply (OctInput.mk.injEq ..).mpr
  simp only [head] at *
  rw [ha]
  exact ⟨rfl,by ring,by ring⟩

lemma reread [Algebra ℚ K] (u : OctHead K) : head (build u) = u := by
  cases u
  apply (OctHead.mk.injEq ..).mpr
  simp only [build]
  refine ⟨?_,?_,?_⟩
  · rw [BRowBridge.two_half];ring
  · ring
  · ring

def octRaw (o : OctInput K) : K[X] :=
  (X^4+lin2 o.b (o.a+1))*(X^4+lin2 o.c o.a)

def tail (o : OctInput K) : Low K :=
  ((0,o.b*o.c),(o.a+1)*o.a)

def crown (u : OctHead K) : K[X] :=
  X^8 + C u.A*X^6 + C u.B*X^5 + C u.G*X^3

lemma low_eval (x y z : K) : low ((x,y),z) = lin4 x y z := rfl
lemma oct_eq (o : OctInput K) :
    octRaw o = crown (head o) + low (tail o) := by
  rw [tail,low_eval]
  simp only [octRaw,crown,head,lin4,lin2,map_add,map_mul,map_zero,map_ofNat,map_one]
  ring

end
end MultiplicationBudget.BOrderedRing
