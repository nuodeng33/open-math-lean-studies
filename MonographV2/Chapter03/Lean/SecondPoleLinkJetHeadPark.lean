import SecondPoleLinkJetLayer

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open SecondPole
noncomputable section
set_option maxHeartbeats 164000
set_option maxRecDepth 15000
local instance (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R

def constant_base {E : Type} [CommRing E] [Algebra ℚ E] (y : Fin 31→E) (u : Fin 10→E)
    (a b : E) := biChartAssignment y ![u 0,u 1,u 2,u 3,u 4,u 5,1,0,0,0] a b

theorem finite_head_park {R : Type} [Field R] (u v : Fin 10→R)
    (hu : ∀ j : Fin 10, j.val<6 → v j=u j) (s : v 7=0) (r : v 8=0) (e : v 9=0) :
    parkC v 1=![u 0,u 1,u 2,u 3,u 4,u 5,1,0,0,0] := by
  unfold parkC
  rw [hu 0 (by decide),hu 1 (by decide),hu 2 (by decide),hu 3 (by decide),
    hu 4 (by decide),hu 5 (by decide),s,r,e]

#print axioms finite_head_park

theorem transfer_constant_heads {E : Type} [Field E] [Algebra ℚ E]
    (z : Fin 31→E) (u v : Fin 10→E) (hs : v 7=0) (hr : v 8=0) (he : v 9=0)
    (hu : ∀ j : Fin 10, j.val<6 → v j=u j)
    (hz : ∀ i : Fin 7, finiteScalePick (finiteLowDegree i)
      ((finiteLowSlope (NormalB.target (fun j => finiteJetMonomial j.val (z j)))
        (finiteLowRowJet v) (finiteJetMonomial 3 (v 9))).coeff (finiteLowDegree i))=0) :
    ∀ a b : E, ConstantHeads (constant_base z u a b) := by
  intro a b
  have p := constant_heads_of_slope z v a b hs hr he hz
  exact Eq.mp (congrArg (fun y : Fin 10→E => ConstantHeads (biChartAssignment z y a b))
    (finite_head_park u v hu hs hr he)) p

#print axioms transfer_constant_heads


#print axioms constant_base

end
end MultiplicationBudget.BReflection.Semilinear
