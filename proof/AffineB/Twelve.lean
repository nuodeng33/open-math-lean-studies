module

public import AffineB.Guard

/-! All four lower powers and the dependent seventh power of the degree-twelve operand. -/
@[expose] public section
namespace MultiplicationBudget.AffineB
open Polynomial OrderedB
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 1800000

variable {K : Type} [Field K]

def W (k l : K) : K[X] := X^4 + lin2 l k

def pivotal (o : OctInput K) (k l : K) (a : RawFour K) : K[X] :=
  (octRaw o+lin4 a.x a.y a.z)*W k l

def addHigh (o : OctInput K) (k l : K) (v : Residue K) : Residue K :=
  let u := head o
  let r := (o.a+1)*o.a
  let s := o.b*o.c
  ⟨v.d₈+r+k*u.A,v.d₆+s+k*r+l*u.B,v.d₅+k*u.G+l*r,v.d₃+l*s⟩

def removeHigh (o : OctInput K) (k l : K) (v : Residue K) : Residue K :=
  let u := head o
  let r := (o.a+1)*o.a
  let s := o.b*o.c
  ⟨v.d₈-r-k*u.A,v.d₆-s-k*r-l*u.B,v.d₅-k*u.G-l*r,v.d₃-l*s⟩

lemma high_left (o : OctInput K) (k l : K) (v : Residue K) :
    removeHigh o k l (addHigh o k l v) = v := by
  cases v
  simp [removeHigh,addHigh]
  exact ⟨by ring,by ring,by ring⟩

lemma high_right (o : OctInput K) (k l : K) (v : Residue K) :
    addHigh o k l (removeHigh o k l v) = v := by
  cases v
  simp [removeHigh,addHigh]
  exact ⟨by ring,by ring,by ring⟩

def adjustLow (o : OctInput K) (k l : K) (a : RawFour K) : Low K :=
  let u := head o
  let r := (o.a+1)*o.a
  let s := o.b*o.c
  ((0,l*a.x+a.b*s),k*s+l*u.G+k*a.y+a.b*r)

def pref (u : OctHead K) (k l : K) (v : Residue K) : K[X] :=
  X^12 + C (u.A+k)*X^10 + C (u.B+l)*X^9 + C v.d₈*X^8 +
  C (u.G+u.A*l+u.B*k)*X^7 + C v.d₆*X^6 + C v.d₅*X^5 + C v.d₃*X^3

lemma reconstruct (o : OctInput K) (k l : K) (a : RawFour K) :
    pivotal o k l a + a.b • octRaw o =
      pref (head o) k l (addHigh o k l (spread (head o) k l a)) + low (adjustLow o k l a) := by
  simp only [pivotal,oct_eq,pref,addHigh,spread,adjustLow,tail,low_eval,crown,W,lin2,lin4,
    smul_eq_C_mul,map_add,map_mul,map_zero]
  ring

lemma dependent (u : OctHead K) (k l : K) :
    u.G+u.A*l+u.B*k = u.G+u.A*(u.B+l)+u.B*(u.A+k)-2*u.A*u.B := by ring

end
end MultiplicationBudget.AffineB
