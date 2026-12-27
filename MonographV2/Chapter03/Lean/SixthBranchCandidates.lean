import SixthBranchInputs
import SixthBranchFreeSection

/-! One literal final section and its three quotients suffice. The
pivots themselves are recovered by uniqueness over the truncated ring. -/
namespace MF25.ReflectionSixthPacket.Source.Calc
open RatJet MultiplicationBudget MultiplicationBudget.BRowBridge Lift Polynomial
set_option maxHeartbeats 1800000
set_option maxRecDepth 32000

structure Plan where
  b : Bool
  n : ℕ
  Y : ArrayP
  T : ArrayP
  Pre : ArrayP
  V : ArrayP
  W : ArrayP
  D : ArrayP
  Q : ArrayP
  U : ArrayP
  H0 : ArrayP
  H1 : ArrayP
  H2 : ArrayP
  H3 : ArrayP

namespace Plan
variable (a : Plan)

def p := root*point a.b 7
def L (j : ℕ) := Expr.lit (diff a.n a.T a.V a.W j)
def P (j : ℕ) := Expr.lit (diff a.n a.Pre a.T a.V j)

structure Base : Prop where
  y : top a.Y 32
  labels : matchesTarget a.b a.n a.Y=true
  t : top a.T 12
  v : top a.V 8
  tBound : bounded a.T=true
  pBound : bounded a.Pre=true
  vBound : bounded a.V=true
  wBound : bounded a.W=true
  first : check a.n 12 a.Y a.T a.Pre=true
  second : check a.n 12 a.Pre a.T a.V=true
  third : check a.n 8 a.T a.V a.W=true

structure Slots : Prop where
  a10 : Expr.agrees a.n (slot a.T 10) (point a.b 0)=true
  b9 : Expr.agrees a.n (slot a.T 9) (point a.b 1*root)=true
  d8 : Expr.agrees a.n (slot a.T 8) (point a.b 2)=true
  z4 : Expr.agrees a.n (slot a.T 4) zero=true
  z0 : Expr.agrees a.n (slot a.T 0) zero=true
  l7 : Expr.agrees a.n (a.L 7) zero=true
  l6 : Expr.agrees a.n (a.L 6) (num 1)=true
  l5 : Expr.agrees a.n (a.L 5) root=true
  p11 : Expr.agrees a.n (a.P 11) a.p=true
  p10 : Expr.agrees a.n (a.P 10) zero=true
  p9 : Expr.agrees a.n (a.P 9) (slot a.V 6*a.p)=true

variable {a : Plan} {A : Type} [CommRing A] [Algebra ℚ A] [Nontrivial A]
    (x : ℕ → A) (hn : x 0^(a.n+1)=0) (h : a.Base)
include hn h

theorem highV : vOf (poly x a.Y) (poly x a.T)=poly x a.V := by
  rw [vOf,(division x hn (by decide) h.t h.tBound h.pBound h.first).1,
    (division x hn (by decide) h.t h.tBound h.vBound h.second).1]

theorem highW : wOf (poly x a.Y) (poly x a.T)=poly x a.W := by
  rw [wOf,highV x hn h,(division x hn (by decide) h.v h.vBound h.wBound h.third).1]

theorem read_L (j : ℕ) : (a.L j).read x=(lOf (poly x a.Y) (poly x a.T)).coeff j := by
  rw [lOf,highV x hn h,(division x hn (by decide) h.v h.vBound h.wBound h.third).2]
  exact value_diff x hn _ h.vBound h.wBound j

theorem read_P (j : ℕ) : (a.P j).read x=(pOf (poly x a.Y) (poly x a.T)).coeff j := by
  rw [pOf,(division x hn (by decide) h.t h.tBound h.pBound h.first).1,
    (division x hn (by decide) h.t h.tBound h.vBound h.second).2]
  exact value_diff x hn _ h.tBound h.vBound j

theorem section_ok (d : a.Slots) :
    PrefixOK (poly x a.Y) (frame a.b x) (a.p.read x) (poly x a.T) := by
  have e {f g : Expr} (he : Expr.agrees a.n f g=true) : f.read x=g.read x := Expr.eq_of_agrees x hn he
  refine ⟨centered x (by decide) h.t,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [←slot_read]; exact e d.a10
  · rw [←slot_read]; exact e d.b9
  · rw [←slot_read]; exact e d.d8
  · rw [←slot_read]; exact e d.z4
  · rw [←slot_read]; exact e d.z0
  · rw [←read_L x hn h]; exact e d.l7
  · rw [←read_L x hn h,e d.l6,num_read,map_one]; rfl
  · rw [←read_L x hn h]; exact e d.l5
  · rw [←read_P x hn h]; exact e d.p11
  · rw [←read_P x hn h]; exact e d.p10
  · rw [←read_P x hn h,highV x hn h,←slot_read]; exact e d.p9

theorem literal_section (d : a.Slots) :
    prefixT (poly x a.Y) (frame a.b x) (a.p.read x)=poly x a.T :=
  free_eq (centered x (by decide) h.y) _ _ (section_ok x hn h d)

theorem actual_eq (d : a.Slots) :
    actual a.b x=(input (poly x a.Y) (poly x a.T) (frame a.b x) (a.p.read x)).vector
      ((point a.b 5).read x) := by
  rw [actual,generic,←target_eq a.b x hn h.y h.labels]
  change equations (poly x a.Y) (frame a.b x) ((point a.b 5).read x) (a.p.read x)=_
  rw [equations,literal_section x hn h d]

#print axioms highV
#print axioms highW
#print axioms read_L
#print axioms read_P
#print axioms literal_section
#print axioms actual_eq
end Plan
end MF25.ReflectionSixthPacket.Source.Calc
