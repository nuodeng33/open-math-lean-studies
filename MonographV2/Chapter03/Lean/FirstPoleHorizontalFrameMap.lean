import FirstPoleHorizontalOriginMap
import FirstPoleHorizontalLowMap
import FirstPoleHorizontalFormulaMap

/-! Residues of the actual secondary direction. All divisions and error terms are attached to one fiber and one nonzero odd scale. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 6300000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

namespace Horizontal

open Linear

namespace FiberRows
variable (a : FiberRows K) (A : ValuationSubring K)

def vf := view A a.ω a.L 6
def vD := interceptD (view A a.ω a.V) (view A a.ω a.W)
def vI := interceptL (view A a.ω a.W) (view A a.ω a.L)
def vU := interceptU (view A a.ω a.W) (view A a.ω a.P)

structure Inputs : Prop where
  sys : a.Main A
  q : A.valuation a.q<1
  d : red A a.d=0
  k : firstK (view A a.ω a.V) (view A a.ω a.W)=0
  b : view A a.ω a.V 5=0
  l : view A a.ω a.W 1=0
  h : directionH (view A a.ω a.V) (view A a.ω a.W)=0
  j : directionJ (view A a.ω a.W) (view A a.ω a.L)=0
  p : view A a.ω a.P 11=0
  n : view A a.ω a.P 7=2*a.vf A/3
  one : reads A (a.V.coeff 1/a.ω) (-2/3)
  low : view A a.ω a.P 3-view A a.ω a.W 2*view A a.ω a.P 5=2*a.vI A/3
  sep : a.vf A=0 → separated (view A a.ω a.V) (view A a.ω a.W)
    (view A a.ω a.L) (view A a.ω a.P)
  degree : a.P.natDegree≤11
  constant : a.D=a.P-freeQuot a.V a.P*a.V
  Dg : (parityGrade A.valuation (A.valuation a.ω)).Good a.D
  Mg : (parityGrade A.valuation (A.valuation a.ω)).Good a.M
  Ng : (parityGrade A.valuation (A.valuation a.ω)).Good a.N
  slot : UpperError A a.ω a.V a.W ((3*a.b+2*a.l)/a.ω)
  ej : UpperError A a.ω a.V a.W a.point.highJ
  en : UpperError A a.ω a.V a.W a.point.highN

variable {A a}
variable (c : a.Inputs A)
include c

theorem Inputs.win : Window A a.ω a.T a.V a.W a.L a.P a.O a.t a.c a.s a.r a.z := c.sys.win
theorem Inputs.five : a.L.coeff 5=a.ω := c.sys.five
theorem Inputs.read_b : reads A (a.b/a.ω) 0 := by
  have p := reads.odd (i:=5) c.win.ne c.win.good.v0 (by decide)
  rw [c.b] at p
  exact p
theorem Inputs.read_l : reads A (a.l/a.ω) 0 := by
  have p := reads.odd (i:=1) c.win.ne c.win.good.w (by decide)
  rw [c.l] at p
  exact p
theorem Inputs.read_f : reads A a.F (a.vf A) :=
  reads.even (i:=6) c.win.good.l (by decide)
theorem Inputs.read_p : reads A a.point.p 0 := by
  have p := reads.odd (i:=11) c.win.ne c.win.good.p (by decide)
  rw [c.p] at p
  exact p
theorem Inputs.read_h : reads A a.point.h 0 := by
  have h := c.win.h_read
  rw [c.h] at h
  exact h
theorem Inputs.read_n : reads A a.point.n (-2*a.vf A/3) := by
  have v := c.win.n_read
  rw [directionN,c.p,c.n] at v
  exact carry v rfl (by ring)
theorem Inputs.read_k : reads A a.point.k 0 := by
  have v := (reads.even (i:=6) c.win.good.v0 (by decide)).sub
    (reads.even (i:=2) c.win.good.w (by decide)).twice
  exact carry v rfl c.k.symm
theorem Inputs.read_lambda : reads A a.lambdaRatio 0 :=
  carry (c.read_b.sub c.read_l.twice) (by unfold lambdaRatio lambdaCol FiberRows.b FiberRows.l;ring) (by ring)
theorem Inputs.read_j : reads A a.point.j 0 := by
  have v := ((reads.odd (i:=3) c.win.ne c.win.good.l (by decide)).sub
    ((reads.even (i:=2) c.win.good.w (by decide)).mul
      (reads.odd (i:=5) c.win.ne c.win.good.l (by decide)))).sub
    ((reads.odd (i:=1) c.win.ne c.win.good.w (by decide)).mul c.read_f)
  apply carry v _ c.j.symm
  dsimp only [point,F,adjustedJ]
  ring
theorem Inputs.read_d : reads A a.d 0 := ⟨c.win.reduced_shift,c.d⟩
theorem Inputs.read_g : reads A a.g 1 := gain_unit c.win c.five c.sys.ex
theorem Inputs.read_x : reads A a.x (a.vf A) := reduced_shift_value c.win c.five c.sys.ex
theorem Inputs.read_I : reads A a.I (a.vI A) := by
  have m := (reads.even (i:=2) c.win.good.l (by decide)).sub
    ((reads.even (i:=2) c.win.good.w (by decide)).mul
      (reads.even (i:=4) c.win.good.l (by decide)))
  exact carry m rfl (by unfold vI interceptL;ring)
theorem Inputs.read_D : reads A a.Δ (a.vD A) :=
  ((reads.even (i:=2) c.win.good.v0 (by decide)).sub
    ((reads.even (i:=4) c.win.good.v0 (by decide)).mul
      (reads.even (i:=2) c.win.good.w (by decide)))).add
    (third_read (reads.even (i:=2) c.win.good.w (by decide)))

#print axioms Inputs.read_D
#print axioms Inputs.read_j
#print axioms Inputs.read_lambda
#print axioms Inputs.read_n
end FiberRows
end Horizontal
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
