import HeptOne

namespace Heptad
open Polynomial
noncomputable section

structure Packet where
  a : ℕ
  b : ℕ
  c : ℕ
  e : ℕ
  f : ℕ
  g : ℕ

def fst : Packet := ⟨4,3,11,0,0,0⟩
def snd : Packet := ⟨0,8,0,3,0,7⟩
def trd : Packet := ⟨1,0,0,2,11,4⟩

def code (r : Packet) := triple ((r.a : ℤ)-r.e) ((r.b : ℤ)-r.f) ((r.c : ℤ)-r.g)

def tally (r : Packet) := r.a+r.b+r.c+r.e+r.f+r.g
def degree (r : Packet) := r.a+3*r.b+2*r.c+6*r.e+4*r.f+5*r.g
def side (r : Packet) (k : ℕ) : ℕ :=
  r.a*(k%7)+r.b*(3*k%7)+r.c*(2*k%7)+r.e*(6*k%7)+r.f*(4*k%7)+r.g*(5*k%7)

def sig (r : Packet) (k : ℕ) : ℤ := 7*(tally r : ℤ)-2*side r k

def active (x : ℤ) := 0 < x.natAbs ∧ x.natAbs+4 ≤ 16

def profile (r : Packet) (x y z : ℤ) : Prop :=
  tally r=18 ∧ 7 ∣ degree r ∧
  sig r 1=7*x ∧ sig r 3=7*y ∧ sig r 2=7*z ∧
  sig r 6= -(7*x) ∧ sig r 4= -(7*y) ∧ sig r 5= -(7*z) ∧
  active x ∧ active y ∧ active z ∧
  x.natAbs ≠ y.natAbs ∧ x.natAbs ≠ z.natAbs ∧ y.natAbs ≠ z.natAbs

theorem packets :
    (3^0%7,3^1%7,3^2%7,3^3%7,3^4%7,3^5%7,3^6%7) =
      (1,3,2,6,4,5,1) ∧
    profile fst 8 (-6) (-2) ∧ profile snd (-4) 8 (-6) ∧ profile trd (-4) (-2) 8 := by
  refine ⟨by decide,?_,?_,?_⟩ <;> unfold profile active <;> repeat' first | apply And.intro | decide

theorem actual : code fst=U ∧ code snd=V ∧ code trd=W := by
  norm_num [code,fst,snd,trd,triple,U,V,W]
  constructor <;> ring

end
end Heptad
