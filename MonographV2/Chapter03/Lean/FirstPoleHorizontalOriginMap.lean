import FirstPoleFreePhase
import FirstPoleFreeFirstRead
import FirstPoleFreeNorm
import FirstPoleFreeThree
import FirstPoleHorizontalLabelsMap

/-! Coordinates for one fiber of the first pencil. Both final quotients use the fifth slot of the very same unreduced remainder. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 6300000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

namespace Horizontal

open Linear

structure FiberRows (K : Type) [Field K] where
  T : K[X]
  V : K[X]
  W : K[X]
  L : K[X]
  P : K[X]
  O : K[X]
  D : K[X]
  M : K[X]
  N : K[X]
  ω : K
  t : K
  z : K
  c : K
  s : K
  r : K
  α : K
  u : K

def actualRows [CharZero K] (x : AffineB.Labels K) (ω : K) : FiberRows K :=
  let w := origInput x
  let Y := AffineB.F x
  let T := sectionT Y w
  let Q := Y/ₘT
  let V := vOf Y T
  let W := wOf Y T
  let U := wbar V W
  ⟨T,V,W,lOf Y T,pOf Y T,Y%ₘT,shiftR0 Q V,shiftR1 Q V U,shiftR2 Q V U,
    ω,w.t,w.t⁻¹,w.c,w.s,w.r,w.x,w.u⟩

namespace FiberRows
variable (a : FiberRows K)

def d := a.z*a.r/a.ω
def q := a.z^2*a.c
def x := a.z*a.s/a.d
def g := gain a.q a.r a.ω
def δ := 2/a.g
def R := Peak.Wide.lower a.T a.V a.W a.L a.P a.O a.z 1 (a.z*a.s) (a.z*a.r)
def K₀ := lowSix a.V a.P a.R a.q a.ω a.g a.x
def L₀ := lowFive a.V a.P a.R a.q a.ω a.g a.x
def J := adjustedJ a.W a.L/a.ω-a.P.coeff 11/a.ω
def F := a.L.coeff 6
def k := a.W.coeff 2
def b := a.V.coeff 5
def l := a.W.coeff 1
def lambdaRatio := lambdaCol a.V a.W/a.ω
def I := a.L.coeff 2-a.k*a.L.coeff 4
def Δ := a.V.coeff 2-a.V.coeff 4*a.k+a.k^3
def U := a.P.coeff 6-2*a.k*a.P.coeff 8
def B := rem7 a.T a.V a.W a.P a.O a.z (a.z*a.s) (a.z*a.r)/a.ω
def sixth (X : K[X]) := X.coeff 6-a.F*(X.coeff 5/a.ω)
def third (X : K[X]) := mixedRow a.W X/a.ω-a.J*(X.coeff 5/a.ω)

def point : Point K :=
  { d := a.d, q := a.q, x := a.x, a := a.δ, v := a.ω^2
    f := a.F, D := a.Δ, k := kCol a.V a.W, l := a.lambdaRatio
    p := a.P.coeff 11/a.ω, j := adjustedJ a.W a.L/a.ω
    h := adjustedH a.V a.W/a.ω, n := adjustedN a.V a.P/a.ω, α := a.α
    r := a.δ*(-(e10 a.T a.V a.W a.P a.O a.z (a.z*a.s) (a.z*a.r)+
      a.x*offset a.T a.V a.W a.P a.O a.z (a.z*a.s) (a.z*a.r) a.ω))
    s := a.k-a.x*(a.l/a.ω)
    y := a.δ*a.q*(a.O.coeff 11/a.ω)+a.x*(a.P.coeff 11/a.ω)*a.k
    k₀ := a.δ*a.K₀
    l₀ := a.δ*a.L₀
    m₀ := a.δ*(a.K₀+a.L₀*a.F+a.B)
    n₀ := (a.I+(a.k^2-a.W.coeff 0)*a.F)/4+
      a.ω^2*a.lambdaRatio*(5*a.lambdaRatio*(-a.V.coeff 4+2*a.W.coeff 0+a.k^2)/256+3/32)
    t := lowThree a.V a.W a.P a.R a.q a.ω a.g a.x
    c₆ := a.sixth a.D, c₃ := a.third a.D
    a₆ := -a.sixth a.M, a₃ := -a.third a.M
    b₆ := -a.sixth a.N, b₃ := -a.third a.N
    n₅ := a.N.coeff 5/a.ω, r₆ := a.W.coeff 0-a.k^2
    r₃ := kCol a.V a.W*(a.V.coeff 6-a.k)+a.V.coeff 4-a.W.coeff 0
    l₆ := a.g*(a3 a.V a.W/a.ω) }

structure Main (A : ValuationSubring K) : Prop where
  win : Window A a.ω a.T a.V a.W a.L a.P a.O a.t a.c a.s a.r a.z
  five : a.L.coeff 5=a.ω
  ex : red A (a.z*a.s)=0
  low : Projected a.V a.W a.L a.P a.D a.M a.N a.ω a.s a.r a.α a.u
  j : a.α*(adjustedJ a.W a.L/a.ω)=adjustedN a.V a.P/a.ω
  p : a.α*(adjustedH a.V a.W/a.ω)=a.P.coeff 11/a.ω
  m : a.M=firstRest a.V a.W a.L a.P
  n : a.N=wbar a.V a.W*secondBase a.V a.W a.L-Polynomial.C (secondHead a.V a.W)*a.V

section
variable [CharZero K] {A : ValuationSubring K}

theorem actual_main (x : AffineB.Labels K) (ω : K) :
    let a := actualRows x ω
    Window A a.ω a.T a.V a.W a.L a.P a.O a.t a.c a.s a.r a.z →
    a.L.coeff 5=a.ω → red A (a.z*a.s)=0 → a.Main A := by
  intro a h y e
  have c := original_expansion x ω h
  have p := original_products x ω
  exact ⟨h,y,e,from_original x ω,p.2,p.1,c.1,c.2.1⟩

#print axioms actual_main
end
end FiberRows
end Horizontal
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
