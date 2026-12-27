import FirstPoleFreeBasic
import FirstPoleFreeBalance
import FirstPoleFreeOuter

/-! A common system for the two order comparisons in the direction with nonzero fifth entry. The scales are elements of the actual field. Each correction is kept as a separate integral coefficient. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 5300000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

namespace Horizontal

open Linear

structure Point (K : Type) where
  d : K
  q : K
  v : K
  a : K
  x : K
  f : K
  D : K
  k : K
  l : K
  p : K
  j : K
  h : K
  n : K
  α : K
  r : K
  s : K
  y : K
  k₀ : K
  l₀ : K
  m₀ : K
  n₀ : K
  t : K
  c₆ : K
  c₃ : K
  a₆ : K
  a₃ : K
  b₆ : K
  b₃ : K
  n₅ : K
  r₆ : K
  r₃ : K
  l₆ : K

namespace Point
variable (w : Point K)
def m := w.j-w.p
def errX := w.x-w.f
def errK := w.k-w.l*w.f
def errM := w.k-w.m+w.l*w.x
def highJ := w.p+2*w.j-w.l*(3*w.D/4+w.f/2+5*w.v*w.l^2/256)
def highN := w.n+2*w.f/3-w.l*w.n₀
def highB := w.b₆-w.D-w.f*(w.n₅-1)+w.k*w.r₆-15*w.v*w.l^2/64

structure Equations : Prop where
  j : w.α*w.j=w.n
  p : w.α*w.h=w.p
  tenth : w.x=w.f-w.v*w.d^2+w.q*w.d*w.r+w.d^2*w.x^2*w.s
  eleventh : w.q*w.p=2*w.d^2*w.x+w.a*w.q*w.d*(w.n+w.d*w.y)
  k : w.k=3*w.d*w.x+2*w.q*w.f+w.q*w.d*w.k₀
  l : w.l=3*w.d+2*w.q+w.q*w.d*w.l₀
  m : w.m=w.d*(w.x+w.f)+w.q*(4*w.f+w.n)+w.q*w.d*w.m₀
  h : w.h=4*w.d^2*w.x+w.q*(2*w.j-w.p)-w.a*w.q*w.d*w.t
  b : w.b₃=w.l*w.b₆-(w.k+w.l*w.f-w.m)*w.n₅-w.h*w.r₃
  six : 0=w.c₆-w.α*(w.a₆+w.errX/(w.a*w.q))-w.α^2*w.b₆+w.α^3*w.errK
  three : 0=w.c₃-w.α*(w.a₃+w.errM/(w.a*w.q))-w.α^2*w.b₃+
    w.α^3*(2*w.k*w.l-w.h-w.m*w.l)

variable (A : ValuationSubring K)

structure Limits (f D L U : ResidueField A) : Prop where
  nd : w.d≠0
  nq : w.q≠0
  d : reads A w.d 0
  q : reads A w.q 0
  v : reads A w.v 0
  a : reads A w.a 2
  x : reads A w.x f
  f₀ : reads A w.f f
  D₀ : reads A w.D D
  k : reads A w.k 0
  l : reads A w.l 0
  p : reads A w.p 0
  j : reads A w.j 0
  h : reads A w.h 0
  n : reads A w.n (-2*f/3)
  r : A.valuation w.r≤1
  s : A.valuation w.s≤1
  y : reads A w.y 0
  k₀ : A.valuation w.k₀≤1
  l₀ : A.valuation w.l₀≤1
  m₀ : A.valuation w.m₀≤1
  n₀ : A.valuation w.n₀≤1
  t : reads A w.t (D-2*f/3)
  c₆ : A.valuation w.c₆≤1
  c₃ : A.valuation w.c₃≤1
  a₆ : A.valuation w.a₆≤1
  a₃ : A.valuation w.a₃≤1
  b₆ : A.valuation w.b₆≤1
  b₃ : A.valuation w.b₃≤1
  r₆ : A.valuation w.r₆≤1
  r₃ : A.valuation w.r₃≤1
  n₅ : reads A w.n₅ (5/3)
  ej : Controlled A w.h (w.k*w.l) w.highJ
  en : Controlled A w.h (w.k*w.l) w.highN
  eb : Controlled A w.h (w.k*w.l) w.highB
  ratio : A.valuation (w.d/w.q)≤1 →
    let i := red A (w.d/w.q)
    3*i^2+i+5≠0 ∧ 9*i^4-3*i^3+22*i^2-2*i+10≠0
  separated : f=0 → (D=0 → L≠0) ∧ (L=0 → U≠0)
  keyK : f=0 → reads A w.k₀ (2*L)
  keyM : f=0 → reads A w.m₀ (2*L/3)
  keyN : f=0 → reads A w.n₀ (L/4)
  keyC₆ : f=0 → reads A w.c₆ U
  keyC₃ : f=0 → reads A w.c₃ (2*L/3)
  keyA₆ : f=0 → reads A w.a₆ (-L)
  keyA₃ : f=0 → reads A w.a₃ D
  nextT : ∀ {ρ : K} {d q F : ResidueField A}, ρ≠0 → reads A ρ 0 →
    reads A (w.d/ρ) d → reads A (w.q/ρ) q → reads A (w.f/ρ) F →
    reads A ((w.t-w.D)/ρ) (-2*F/3-2*d*L-2*q*L/3)
  nextA : ∀ {ρ : K} {d q F : ResidueField A}, D=0 → ρ≠0 → reads A ρ 0 →
    reads A (w.d/ρ) d → reads A (w.q/ρ) q → reads A (w.f/ρ) F →
    reads A ((w.a₃-w.D)/ρ) (-2*F/3-(3*d+2*q)*L)
  roughT : Controlled A w.d w.q (w.t-w.D-w.f*w.l₆)
  limitT : reads A w.l₆ (-2/3)

variable {w}
theorem Equations.cross (g : w.Equations) : w.p*w.j=w.n*w.h := by rw [←g.p,←g.j];ring

theorem Equations.err (g : w.Equations) : w.errK=3*w.d*w.errX+w.q*w.d*(w.k₀-w.l₀*w.f) := by
  unfold errX errK
  rw [g.l,g.k]
  ring

theorem Equations.combined (g : w.Equations) :
    w.h=6*w.d^2*w.x+w.a*w.q*w.d*(w.n+w.d*w.y-w.t)+2*w.q*w.m := by
  unfold Point.m
  linear_combination g.h+g.eleventh

#print axioms Equations.cross
#print axioms Equations.err
#print axioms Equations.combined
end Point


section
variable {A : ValuationSubring K}
variable {x y z : K} {u v : ResidueField A}

theorem carry (h : reads A x u) (p : y=x) (r : v=u) : reads A y v := by rw [p,r];exact h

theorem cut_zero (h : reads A x 0) : A.valuation x<1 := (red_vanish h.1).mp h.2

theorem proper (h : reads A x u) (f : u≠0) : x≠0 :=
  A.valuation.ne_zero_iff.mp ((val_unit h f).trans_ne one_ne_zero)

theorem read_eq (h : reads A x u) (k : reads A x v) : u=v := h.2.symm.trans k.2
theorem read_unit (h : x≠0) (A : ValuationSubring K) : reads A (x/x) 1 := by
  rw [div_self h]
  exact ⟨(map_one _).le,red_one _⟩

theorem ratio_tiny (p : A.valuation x<A.valuation y) : reads A (x/y) 0 := by
  apply reads.of_lt
  rw [map_div₀]
  exact (div_lt_one₀ (zero_le.trans_lt p)).mpr p

theorem ratio_bounded (n : y≠0) (p : A.valuation x≤A.valuation y) :
    reads A (x/y) (red A (x/y)) := by
  apply reads.of_le
  rw [map_div₀]
  exact (div_le_one₀ (pos_of_ne_zero (A.valuation.ne_zero_iff.mpr n))).mpr p

theorem remove (h : reads A (x*y) u) (p : reads A y v) (n : v≠0) :
    reads A x (u/v) := by
  have k := reads.of_le (drop_right h p n)
  exact ⟨k.1,(eq_div_iff n).mpr (read_eq (k.mul p) h)⟩

theorem self_small (z₀ : reads A z 0) (nz : z≠0) (p : A.valuation (x/z)≤1) :
    reads A x 0 := by
  have e := (reads.of_le p).mul z₀
  rwa [div_mul_cancel₀ _ nz,mul_zero] at e

theorem cross_read {a b c d : K} {A₀ B₀ C₀ D₀ : ResidueField A}
    (p : reads A a A₀) (q : reads A b B₀) (r : reads A c C₀) (s : reads A d D₀)
    (e : a*b=c*d) : A₀*B₀=C₀*D₀ := by
  have z := p.mul q
  rw [e] at z
  exact read_eq z (r.mul s)

theorem square_read (h : reads A x u) : reads A (x^2) (u^2) := by
  rw [pow_two,pow_two]
  exact h.mul h

theorem third_read (h : reads A x u) : reads A (x^3) (u^3) := by
  rw [pow_succ x 2,pow_succ u 2]
  exact (square_read h).mul h

#print axioms ratio_tiny
#print axioms remove
#print axioms cross_read
end

end Horizontal
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
