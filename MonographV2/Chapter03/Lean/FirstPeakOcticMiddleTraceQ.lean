import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact projection identities for the Q column of the intermediate-constant chart. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Middle
set_option maxHeartbeats 13000000
set_option maxRecDepth 85000
variable {K : Type} [Field K] [CharZero K]
namespace ColumnQ
def vN (p : K) :=
  (4+
      3*p)/24
def vE (p : K) :=
  (-16*p+
      9*p^3)/48
def vH (p : K) :=
  (480+
      232*p+
      252*p^2+
      9*p^3)/144
def vT (p : K) :=
  (-160-
      120*p-
      36*p^2-
      27*p^3)/288
def vA (_p : K) :=
  (0:K)
def vB (p : K) :=
  (-40-
      9*p^2)/54
def vC (_p : K) :=
  (0:K)
def vL (_p : K) :=
  (0:K)
def vF (p : K) :=
  (7680+
      5632*p+
      3552*p^2+
      4464*p^3+
      1512*p^4+
      486*p^5+
      243*p^6)/3456
def vG (p : K) :=
  (-4915200*p^2-
      2375680*p^3+
      1843200*p^4+
      2045952*p^5+
      2011392*p^6-
      67392*p^7-
      513216*p^8-
      174960*p^9-
      183708*p^10-
      6561*p^11)/17915904
def vW (p : K) :=
  (799596+
      126846*p+
      195453*p^2)/4056640
def vZ (p : K) :=
  (-834792+
      1736208*p+
      65151*p^2)/8113280
def vU (p : K) :=
  (7657167434615441326080000+
      127619457243590688768000*p-
      1438581923085927757230080*p^2-
      2284590558256714950712320*p^3+
      16061947358096211754752*p^4+
      530477274151865736186048*p^5-
      1051329158550113344128*p^6+
      190428224051052155295360*p^7-
      60863795816324881866660*p^8-
      2503967959778892445233*p^9)/12761945724359068876800000
def vV (p : K) :=
  (30887516494720505079072+
      1526998407391728677808*p+
      396824800277950489368*p^2+
      1413123712642107236466*p^3-
      834655986592964148411*p^4)/22156155771456716800000

theorem poles (p : K) (a : vH p=0) (b : vE p+6*vT p=0) : False := by
  have bad : (1:K)=0 := by
    unfold vH at a
    unfold vE vT at b
    linear_combination (799596+
      126846*p+
      195453*p^2)/4056640*a+(-834792+
      1736208*p+
      65151*p^2)/8113280*b
  exact one_ne_zero bad

theorem first (p : K) :
    vF p= -(vE p)^2-6*vT p*vE p+4*vN p*vH p := by
  unfold vF vE vT vN vH
  ring

theorem second (p : K) :
    vG p=vA p*(vE p)^3+vB p*(vE p)^2*vH p+vC p*vE p*(vH p)^2+vL p*(vH p)^3 := by
  unfold vG vA vE vB vH vC vL
  ring

theorem identity (p : K) : vU p*vF p+vV p*vG p=p+4/3 := by
  unfold vU vF vV vG
  ring

#print axioms poles
#print axioms first
#print axioms second
#print axioms identity
end ColumnQ
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Middle
