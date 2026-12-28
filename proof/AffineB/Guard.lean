module

public import AffineB.Octic

/-! The fourth gate has exactly one pivot. Neither the difference of the degree-twelve factors nor a projected flag is inverted. -/
@[expose] public section
namespace MultiplicationBudget.AffineB
open Polynomial OrderedB
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 1800000

structure RawFour (K : Type) where
  x : K
  y : K
  z : K
  b : K

structure Residue (K : Type) where
  d₈ : K
  d₆ : K
  d₅ : K
  d₃ : K

variable {K : Type} [Field K]

def guard (u : OctHead K) (k l : K) := u.G-u.A*l-u.B*k+2*k*l

def spread (u : OctHead K) (k l : K) (x : RawFour K) : Residue K :=
  ⟨x.z+x.b,x.y+k*x.z+u.A*x.b,x.x+l*x.z+u.B*x.b,l*x.y+k*x.x+u.G*x.b⟩

def solve (u : OctHead K) (k l : K) (p : Residue K) : RawFour K :=
  let b := (p.d₃-k*p.d₅-l*p.d₆+2*k*l*p.d₈)/guard u k l
  let z := p.d₈-b
  ⟨p.d₅-l*z-u.B*b,p.d₆-k*z-u.A*b,z,b⟩

lemma recover (u : OctHead K) (k l : K) (x : RawFour K) (h : guard u k l ≠ 0) :
    solve u k l (spread u k l x) = x := by
  have hb : ((spread u k l x).d₃-k*(spread u k l x).d₅-l*(spread u k l x).d₆+
      2*k*l*(spread u k l x).d₈)/guard u k l = x.b := by
    apply (div_eq_iff h).mpr
    simp only [spread,guard]
    ring
  unfold solve
  rw [hb]
  cases x
  apply (RawFour.mk.injEq ..).mpr
  simp only [spread]
  refine ⟨?_,?_,?_,trivial⟩ <;> ring

lemma return_rows (u : OctHead K) (k l : K) (p : Residue K) (h : guard u k l ≠ 0) :
    spread u k l (solve u k l p) = p := by
  cases p with
  | mk a b c d =>
    apply (Residue.mk.injEq ..).mpr
    simp only [solve]
    refine ⟨?_,?_,?_,?_⟩
    · ring
    · ring
    · ring
    have he := div_mul_cancel₀ (d-k*c-l*b+2*k*l*a) h
    unfold guard at *
    linear_combination he

end
end MultiplicationBudget.AffineB
