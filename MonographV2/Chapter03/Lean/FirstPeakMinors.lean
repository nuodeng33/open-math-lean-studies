import FirstPeakEdges

/-! Unit minors on the tenth and ninth axes after specialization. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000

open MF25.ReflectionSixthPacket Source Source.Calc RatJet
namespace Head
variable {K : Type} [Field K] [CharZero K] (w : RowInput K) (p : K)

def c6 (h : Division K) := h.V.coeff 6-2*h.W.coeff 2
def c5 (h : Division K) := h.V.coeff 5-2*h.W.coeff 1
def c3 (h : Division K) :=
  2*(h.V.coeff 5-h.W.coeff 1)*(h.V.coeff 6-h.W.coeff 2)-h.V.coeff 3

theorem tenth (ha : w.a=1) (hb : w.b=0) (hg : w.g≠0) :
    let h := trial (X^32) w p
    c6 h*w.g-w.f*c5 h≠0 := by
  obtain ⟨a,b,c,d⟩ := edges w p
  dsimp only [c6,c5]
  rw [a,b,c,d,ha,hb]
  norm_num [hg]

theorem ninth (hx : w.x=0) (ha : w.a=0) (hb : w.b=1)
    (eq : slopeExpr (X^32) w p=0) :
    let h := trial (X^32) w p
    c6 h*w.g-w.f*c5 h≠0 ∨ c5 h*(h.L.coeff 3-p)-w.g*c3 h≠0 := by
  obtain ⟨a,b,c,d⟩ := edges w p
  have e := (subsidiary w p).1
  have j := (main w p).2.1
  dsimp only [Division.J,Division.k,Division.l] at j
  dsimp only [c6,c5,c3]
  rw [a,b,c,d,e,ha,hb]
  by_cases hf : w.f=0
  · right
    change (trial ((X:K[X])^32) w p).L.coeff 3-
      (trial (X^32) w p).W.coeff 2*w.g-(trial (X^32) w p).W.coeff 1*w.f=_ at j
    rw [c,d,ha,hb,hf] at j
    norm_num at j
    rw [j]
    rcases alternatives w p hx ha hb eq with rfl|rfl <;> norm_num
  left
  norm_num [hf]

#print axioms tenth
#print axioms ninth
end Head
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
