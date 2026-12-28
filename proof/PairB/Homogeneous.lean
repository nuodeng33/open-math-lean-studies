module

public import PairB.Columns

/-! The corrected homogeneous column of PAIR-B-BOUND and its exact value on the infinite slice. -/
@[expose] public section
namespace MultiplicationBudget.PairB
open Polynomial ABCCommon Filter Topology Set
noncomputable section

def ta (z : Data) (p q : ℝ) := q*z.2.2 0-p
def tc (z : Data) (p q : ℝ) := q*z.2.1 0+p*z.1 2
def tf (z : Data) (p q : ℝ) := q*z.2.1 1+p*z.1 3

def tC (z : Data) (p q : ℝ) :=
  q^2*z.2.2 1 + p*q*z.1 5 - ta z p q * tc z p q

def tJ (z : Data) (p q : ℝ) :=
  q^2*z.2.2 2 + p*q*z.1 6 - ta z p q * tf z p q

def hom (z : Data) (p q : ℝ) : Triple :=
  ![-q^3*z.2.2 3 + p*tC z p q + p*q*ta z p q*z.1 5,
    -q^3*z.2.2 4 + p*q^2*ρ z.1 + p*tJ z p q + p*q*ta z p q*z.1 6,
    -q^3*z.2.2 5 - p*q^2*z.1 0*ρ z.1 + tc z p q*tJ z p q +
      tf z p q*tC z p q + p*q*ta z p q*z.1 7]

theorem hom_zero (z : Data) (p : ℝ) : hom z p 0 = p^3 • atPole z.1 := by
  funext i
  fin_cases i <;> simp [hom,tC,tJ,ta,tc,tf,atPole] <;> ring

set_option maxHeartbeats 600000 in
theorem hom_chart (z : Data) (b q : ℝ) :
    hom z (b*q) q = (-q^3) • y z b := by
  funext i
  fin_cases i <;> simp [hom,tC,tJ,ta,tc,tf,y,first,second,third,c,f,n,Z] <;> ring

set_option maxHeartbeats 600000 in
theorem cont_hom {α : Type*} [TopologicalSpace α] {z : α → Data} {p q : α → ℝ}
    (hz : Continuous z) (hp : Continuous p) (hq : Continuous q) :
    Continuous (fun i => hom (z i) (p i) (q i)) := by
  apply continuous_pi
  intro j
  fin_cases j <;> simp [hom,tC,tJ,tc,tf,ta,ρ] <;> fun_prop

end
end MultiplicationBudget.PairB
