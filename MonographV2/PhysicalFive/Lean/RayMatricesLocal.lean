import RayMatricesSlots

/-! The three scales and the seven canonical local rows. The first three
rows are evaluated in one order only. Row three is the double position. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 7000
open MF25.Crossing44.Reconstructed MF25.RayJet Transition45 BoxCheck.Four
open scoped Matrix

def scaleAt : Fin 3 → K := ![70,137,214]
def firstAt : Fin 7 → K := ![281,281,97,0,0,0,0]
def secondAt : Fin 7 → K := ![97,113,113,0,281,97,113]

def localCenter (i : Fin 3) (j : Fin 7) : Input K :=
  centerK (scaleAt i) (firstAt j) (secondAt j)

def localKernel (i : Fin 3) (j : Fin 7) : Input K :=
  if j.val < 4 then 0 else
  let D := fun r => (localCenter i 3).2.2.1 r - (localCenter i j).2.2.1 r
  (0,D,fun r => -rev (secondAt j) * D r,1,secondAt j)

def localStep (i : Fin 3) (j : Fin 7) : Input K := unflattenK (fun r => C i j r 0)

structure LocalRow (i : Fin 3) (j : Fin 7) : Prop where
  model : ∀ x y, B i j x y = augK Jet.modelJ (localCenter i j) (localKernel i j) (basisK y) x
  shape : ∀ y, d i j y = augK Jet.shapeJ (localCenter i j) (localKernel i j) (basisK y) 0
  cubic_model : 4 ≤ j.val → ∀ r, p i j r =
    cubicK Jet.modelJ (localCenter i j) (localKernel i j) (localStep i j) r
  cubic_shape : 4 ≤ j.val → q i j =
    cubicK Jet.shapeJ (localCenter i j) (localKernel i j) (localStep i j) 0

theorem scale_index_eq {k : K} (h : k ∈ scales) : scaleAt (scaleIndex k) = k := by
  simp only [scales,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl <;> decide +kernel

theorem second_index_eq {a : K} (h : a ∈ residues) :
    secondAt (mixedSlot421 (posIndex a)) = a := by
  simp only [residues,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl <;> decide +kernel

#print axioms scale_index_eq
#print axioms second_index_eq
end
end StructureCompetition.Physical45.CompensationRoots.SevenPlace
