import SevenColumnStart
import RayMatricesLocal

/-! Exact checks of the rows and the cubic observations. Bound, digit,
and third-order conditions concern the very same packed computation. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
noncomputable section
set_option maxRecDepth 7500
set_option maxHeartbeats 1000000

def values (w : Block) (b : Fin 39 → K) (s : ℕ) (v : K) :=
  bound w < Columns.radix ∧
    (∀ j : Fin 39, (Columns.digit (word w) j.val : K) = b j) ∧
    (third w s : K) = v

instance (w : Block) (b : Fin 39 → K) (s : ℕ) (v : K) :
    Decidable (values w b s v) := by unfold values; infer_instance

def physical (i : Fin 3) (j : Fin 7) :=
  start (localCenter i j) (localKernel i j) (localStep i j)

def validModel (i : Fin 3) (j : Fin 7) (r : Fin 39) :=
  values (modelJ (physical i j) r) (B i j r) (localStep i j).2.2.2.1.val (p i j r)

def validShape (i : Fin 3) (j : Fin 7) :=
  values (shapeJ (physical i j) 0) (SevenPlace.d i j) (localStep i j).2.2.2.1.val (q i j)

instance (i : Fin 3) (j : Fin 7) (r : Fin 39) :
    Decidable (validModel i j r) := by unfold validModel; infer_instance
instance (i : Fin 3) (j : Fin 7) :
    Decidable (validShape i j) := by unfold validShape; infer_instance

theorem close (i : Fin 3) (j : Fin 7)
    (h : ∀ r : Fin 39, validModel i j r) (t : validShape i j) : LocalRow i j := by
  have hi := initial (localCenter i j) (localKernel i j) (localStep i j)
  refine ⟨?_,?_,?_,?_⟩
  · intro r a
    exact ((h r).2.1 a).symm.trans (decoded ((hi a).model r) (h r).1)
  · intro a
    exact (t.2.1 a).symm.trans (decoded (hi a).shape t.1)
  · intro _ r
    exact (h r).2.2.symm.trans (observed ((hi 0).model r))
  intro _
  exact t.2.2.symm.trans (observed (hi 0).shape)

#print axioms close
end
end StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
