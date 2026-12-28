module
public import Ch6Upper.Ch6SevenFlagSieveCore
public import KhanBounds.NormalizeCore

@[expose] public section

/-! Actual normalized flag history with all earlier paid products kept
in the growing genuine register space. The integer state is exactly the
printed recurrence state; no fabricated product or unrelated span. -/
namespace MF25.SevenFlag
open Polynomial MultiplicationBudget
open BudgetAsymptotics.Circuit ReverseBounds KhanBounds
noncomputable section
variable {K : Type} [Field K] [CharZero K]

structure NormalizedStep (V : Space K) (D : Finset ℕ)
    (f g v u : K[X]) : Prop where
  left : Clean V f
  right : Clean V g
  ord : g.natDegree≤f.natDegree
  outside : f*g∉V
  correction : v∈V
  fresh : (f*g-v).natDegree∉D
  le : (f*g-v).natDegree≤(f*g).natDegree
  monic : u.Monic
  normalized : u=(f*g-v).leadingCoeff⁻¹ • (f*g-v)
  degree : u.natDegree=(f*g-v).natDegree
  rows : ∀ j∈D,u.coeff j=0
  span_eq : adjoin V (f*g)=adjoin V u
  pivots : Pivots (adjoin V (f*g)) (insert (f*g-v).natDegree D)

inductive ActualTrail : Space K→State→Prop
  | start : ActualTrail (inputs K) start
  | step {V : Space K} {s : State} {f g v u : K[X]}
      (old : ActualTrail V s) (data : NormalizedStep V s.old f g v u) :
      ActualTrail (adjoin V (f*g)) (addEdge s f.natDegree g.natDegree (f*g-v).natDegree)

end
end MF25.SevenFlag
