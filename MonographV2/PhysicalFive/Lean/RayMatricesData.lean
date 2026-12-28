import RayChart421
import PhysicalJetCertified

/-! Exact inputs needed from the arithmetic computation at the chosen prime. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 7000
open MF25.Crossing44.Reconstructed MF25.RayJet Transition45 BoxCheck.Four
open scoped Matrix

abbrev Matrices39 := Site → Matrix (Fin 39) (Fin 39) K

def minor421 (C : Matrices39) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun i j => Fin.cases (C contactSite 38 (cubicSlot j))
    (fun h => C (mixed h) 37 (cubicSlot j)) i

structure Certificate421 (B C : Matrices39) (d : Site → Fin 39 → K)
    (p : Fin 3 → Fin 39 → K) (q : Fin 3 → K) : Prop where
  right : ∀ i, B i * C i = 1
  rank : (minor421 C).det ≠ 0
  separate : Function.Injective (fun i => dotProduct (d i) (fun r => C i r 0))
  cubic : ∀ j, q j ≠ dotProduct (d (mixed j)) ((C (mixed j)).mulVec (p j))

def flatModel (z : Roots) (i : Site) : Marks45.Chart →L[ℝ] Active :=
  aug (Marks45.model 0) (sites z i) (jetKernel z i) sigmaCLM

def flatShape (z : Roots) (i : Site) : Marks45.Chart →L[ℝ] Transition45.Shape :=
  aug (Marks45.shape 0) (sites z i) (jetKernel z i) sigmaCLM

def cubicModel (z : Roots) (j : Fin 3) : Marks45.Chart →L[ℝ] Active :=
  cubic (Marks45.model 0) (sites z (mixed j)) (jetKernel z (mixed j)) sigmaCLM

def cubicShape (z : Roots) (j : Fin 3) : Marks45.Chart →L[ℝ] Transition45.Shape :=
  cubic (Marks45.shape 0) (sites z (mixed j)) (jetKernel z (mixed j)) sigmaCLM

structure Transfer421 (z : Roots) (B C : Matrices39) (d : Site → Fin 39 → K)
    (p : Fin 3 → Fin 39 → K) (q : Fin 3 → K) : Prop where
  model : ∀ i r c, FRed (flatModel z i (basis c) r) (B i r c)
  shape : ∀ i c, FRed (flatShape z i (basis c) 0) (d i c)
  cubic_model : ∀ j u, RInput u (unflattenK (fun i => C (mixed j) i 0)) →
    ∀ i, FRed (cubicModel z j u i) (p j i)
  cubic_shape : ∀ j u, RInput u (unflattenK (fun i => C (mixed j) i 0)) →
    FRed (cubicShape z j u 0) (q j)

theorem kick_column (i : Fin 4) : kick (Pi.single i 1) = Pi.single (cubicSlot i) 1 := by
  apply active_split.injective
  change active_split (active_split.symm (0,Pi.single i 1)) = _
  rw [active_split.apply_symm_apply]
  refine Prod.ext ?_ ?_
  · funext j
    have n : otherSlot j ≠ cubicSlot i := fun e => by
      have h : (Sum.inl j : Fin 35 ⊕ Fin 4) = Sum.inr i := active_slots.injective e
      cases h
    rw [read_other,Pi.single_eq_of_ne n]
    rfl
  funext j
  rw [read_cubic]
  by_cases e : j = i
  · simp [e]
  have n : cubicSlot j ≠ cubicSlot i := fun h => by
    have u : (Sum.inr j : Fin 35 ⊕ Fin 4) = Sum.inr i := active_slots.injective h
    exact e (Sum.inr.inj u)
  simp only [Pi.single_eq_of_ne e,Pi.single_eq_of_ne n]

#print axioms kick_column
end
end StructureCompetition.Physical45.CompensationRoots.SevenPlace
