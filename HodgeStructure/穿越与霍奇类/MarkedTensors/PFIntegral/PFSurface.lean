import Mathlib.Tactic.Ring
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Group.Hom.Instances

namespace PFInt

structure Rad where
  a : ℤ
  b : ℤ
  c : ℤ
  w : ℤ

structure Cross where
  ab : ℤ
  ac : ℤ
  aw : ℤ
  bc : ℤ
  bw : ℤ
  cw : ℤ

def byTwo (s t : Rad) : Cross :=
  ⟨s.a*t.b+s.b*t.a, s.a*t.c+s.c*t.a, s.a*t.w+s.w*t.a, s.b*t.c+s.c*t.b,
    s.b*t.w+s.w*t.b,s.c*t.w+s.w*t.c⟩

def read (q : ℤ) (x : Cross) := x.ac - x.bc - q*x.ab

theorem fourColumns (q : ℤ) (r : Rad) :
    read q (byTwo ⟨1,1,q,q⟩ r) = -(2*q*r.b) := by
  simp only [byTwo,read]
  ring

def residualInts (q : ℤ) : Cross := ⟨0,1,1,0,0,q⟩

theorem targetUnit (q : ℤ) : read q (residualInts q) = 1 := by simp [read,residualInts]

/-- Integral two-slot Gysin computation with letters h,f and their point classes. -/
structure Pair where
  p₁ : ℤ
  p₂ : ℤ
  hh : ℤ
  hf : ℤ
  fh : ℤ
  ff : ℤ

def columnK3 (g u v w t : ℤ) : Pair := ⟨g*u+v,g*w+t,u+w,t,v,0⟩
def readK3 (p : Pair) := p.fh - p.p₁

theorem probeK3 (g u v w t : ℤ) :
    readK3 (columnK3 g u v w t) = -(g*u) := by
  simp only [readK3,columnK3]
  ring

theorem defectK3 : readK3 ⟨0,0,0,-1,1,0⟩ = 1 := by decide +kernel

structure Block where
  e : ℤ
  f : ℤ
  u : ℤ
  w : ℤ

def gram (x y : Block) := x.e*y.f+x.f*y.e+x.u*y.w+x.w*y.u
def shift (d : ℤ) (x : Block) : Block :=
  ⟨x.e+x.w,x.f-d*x.w,x.u+d*x.e-x.f+d*x.w,x.w⟩

theorem shift_isometry (d : ℤ) (x y : Block) :
    gram (shift d x) (shift d y) = gram x y := by
  simp only [gram,shift]
  ring

theorem shift_fixes_h (d : ℤ) : shift d ⟨1,d,0,0⟩ = ⟨1,d,0,0⟩ := by
  simp [shift]

theorem separation (q t : ℤ) : 1 + 2*q*t - (2*q)*t = 1 := by ring

section Surface
variable {R : Type} [CommRing R]
variable (a b c w h q L : R)
def low := a + b + q*(c+w)
def correction := a - b + q*(c+w)
def residual := a*(c+w)+q*c*w

theorem liftColumns (sa : a^2=0) (sb : b^2=0) (sc : c^2=0) (sw : w^2=0) :
    low a b c w q * correction a b c w q = 2*q*residual a c w q := by
  calc
    _ = a^2 - b^2 + q^2*(c^2+w^2) + 2*q*residual a c w q := by
      unfold correction residual low
      ring
    _ = _ := by rw [sa,sb,sc,sw];ring

theorem restriction (sa : a^2=0) (sb : b^2=0) (sc : c^2=0) (sw : w^2=0)
    (hyp : 2*q*L*h + low a b c w q = 0) :
    2*q*residual a c w q = -(2*q*L*h*correction a b c w q) := by
  have e := liftColumns a b c w q sa sb sc sw
  rw [← e,show low a b c w q = -(2*q*L*h) from eq_neg_of_add_eq_zero_right hyp]
  ring

theorem torsion (sa : a^2=0) (sb : b^2=0) (sc : c^2=0) (sw : w^2=0)
    (hyp : 2*q*L*h + low a b c w q = 0) (f p : R) (cup : f*h=p) :
    (2*q)*(f*(residual a c w q+h*c) - p*(c-L*correction a b c w q))=0 := by
  rw [← cup]
  calc
    _ = f*(2*q*residual a c w q + 2*q*L*h*correction a b c w q) := by ring
    _ = _ := by rw [restriction a b c w h q L sa sb sc sw hyp, neg_add_cancel, mul_zero]

/-- In the higher Chow application this is used with an actual compatible lift. -/
theorem integralCancellation {G : Type} [AddCommGroup G] [Module R G]
    (sa : a^2=0) (sb : b^2=0) (sc : c^2=0) (sw : w^2=0)
    (hyp : 2*q*L*h + low a b c w q = 0)
    (t u e : G) (compatible : t=(2*q) • u) (point : h • u=e) :
    (residual a c w q+h*c) • t = (c-L*correction a b c w q) • ((2*q) • e) := by
  rw [compatible, ← point, ←mul_smul, ←mul_smul, ←mul_smul]
  congr 1
  calc
    _ = 2*q*residual a c w q + (h*c)*(2*q) := by ring
    _ = _ := by rw [restriction a b c w h q L sa sb sc sw hyp];ring

/-- The integral primitive test, allowing the ambient coefficient ring
    to have torsion. K is M/2, so M = 2 K. -/
theorem primitive (sa : a^2=0) (sb : b^2=0) (sc : c^2=0) (sw : w^2=0)
    (sh : h^3=0) (K : R) :
    (2*K*h+low a b c w q) *
      ((a*b-K*h*(a+b)+2*K^2*h^2)*(c-w)) = 0 := by
  have aux : (2*K*h+a+b)*(a*b-K*h*(a+b)+2*K^2*h^2) = 0 := by
    calc
      _ = 4*K^3*h^3 + a^2*(b-K*h)+b^2*(a-K*h) := by ring
      _ = 0 := by rw [sa,sb,sh];ring
  have ew : (c+w)*(c-w)=0 := by
    calc
      _ = c^2-w^2 := by ring
      _ = 0 := by rw [sc,sw,sub_self]
  calc
    _ = (2*K*h+a+b)*(a*b-K*h*(a+b)+2*K^2*h^2)*(c-w)+
        q*(a*b-K*h*(a+b)+2*K^2*h^2)*((c+w)*(c-w)) := by unfold low;ring
    _ = 0 := by rw [aux,ew];ring

theorem pairing (sa : a^2=0) (sb : b^2=0) (sc : c^2=0) (sw : w^2=0)
    (K p : R) (sh : h*p=0) :
    ((a*b-K*h*(a+b)+2*K^2*h^2)*(c-w)) * (p*(c-L*correction a b c w q)) =
      -(p*a*b*c*w) := by
  have paux : (a*b-K*h*(a+b)+2*K^2*h^2)*p = a*b*p := by
    calc
      _ = a*b*p + (2*K^2*h-K*(a+b))*(h*p) := by ring
      _ = _ := by rw [sh];ring
  have waux : (c-w)*(c-L*correction a b c w q) =
      -(c*w) - (c-w)*L*(a-b) := by
    calc
      _ = -(c*w) - (c-w)*L*(a-b) + c^2 - L*q*(c^2-w^2) := by unfold correction;ring
      _ = _ := by rw [sc,sw];ring
  have abaux : a*b*(a-b) = 0 := by
    calc
      _ = a^2*b - a*b^2 := by ring
      _ = 0 := by rw [sa,sb];ring
  calc
    _ = ((a*b-K*h*(a+b)+2*K^2*h^2)*p)*((c-w)*(c-L*correction a b c w q)) := by ring
    _ = -(p*a*b*c*w) - p*(c-w)*L*(a*b*(a-b)) := by rw [paux,waux]; ring
    _ = _ := by rw [abaux]; ring

end Surface
end PFInt
