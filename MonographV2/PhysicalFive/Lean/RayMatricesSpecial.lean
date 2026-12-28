import SevenActualJets
import RayMatricesData

/-! Specialization of all columns and of the cubic terms evaluated on
the first inverse column. Everything uses the same physical residue. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 7000
open MF25.Crossing44.Reconstructed MF25.RayJet Transition45 BoxCheck.Four
open scoped Matrix

def kernelK (k : K) (u : Fin 3 → K) : Site → Input K
  | .inl _ => 0
  | .inr j =>
    let D := fun i => (siteK k u contactSite).2.2.1 i - (siteK k u (mixed j)).2.2.1 i
    (0,D,fun i => -rev (u j) * D i,1,u j)

def model421 (k : K) (u : Fin 3 → K) : Matrices39 :=
  fun i => Matrix.of fun x y => augK Jet.modelJ (siteK k u i) (kernelK k u i) (basisK y) x

def observer421 (k : K) (u : Fin 3 → K) (i : Site) (y : Fin 39) : K :=
  augK Jet.shapeJ (siteK k u i) (kernelK k u i) (basisK y) 0

def cubeModel421 (k : K) (u : Fin 3 → K) (C : Matrices39) (j : Fin 3) (i : Fin 39) : K :=
  cubicK Jet.modelJ (siteK k u (mixed j)) (kernelK k u (mixed j))
    (unflattenK (fun r => C (mixed j) r 0)) i

def cubeShape421 (k : K) (u : Fin 3 → K) (C : Matrices39) (j : Fin 3) : K :=
  cubicK Jet.shapeJ (siteK k u (mixed j)) (kernelK k u (mixed j))
    (unflattenK (fun r => C (mixed j) r 0)) 0

variable {z : Roots} {k : K} {u : Fin 3 → K}

theorem Reduced.kernel_red (h : Reduced z k u) (i : Site) :
    RInput (jetKernel z i) (kernelK k u i) := by
  cases i with
  | inl i => exact zero_input
  | inr j =>
    have red (i) := ((h.positions contactSite).right i).sub ((h.positions (mixed j)).right i)
    have hi := (h.vals j).2.inv (residue_ne_zero (h.vals j).1)
    refine ⟨fun _ => FRed.of_nat 0,red,?_,FRed.of_nat 1,(h.vals j).2⟩
    intro i
    simp only [kernelK,rev_eq (residue_ne_zero (h.vals j).1)]
    exact hi.neg.mul (red i)

theorem Reduced.transfer (h : Reduced z k u) (C : Matrices39) :
    Transfer421 z (model421 k u) C (observer421 k u) (cubeModel421 k u C) (cubeShape421 k u C) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i r c
    exact aug_red (fixed_model_analytic _) model_tracks (h.positions i) (h.kernel_red i) (red_basis c) r
  · intro i c
    exact aug_red (fixed_shape_analytic _) shape_tracks (h.positions i) (h.kernel_red i) (red_basis c) 0
  · intro j v hv i
    exact odd_piece_red (fixed_model_analytic _) model_tracks (h.positions (mixed j))
      (h.kernel_red (mixed j)) hv i
  intro j v hv
  exact odd_piece_red (fixed_shape_analytic _) shape_tracks (h.positions (mixed j))
    (h.kernel_red (mixed j)) hv 0

#print axioms Reduced.kernel_red
#print axioms Reduced.transfer
end
end StructureCompetition.Physical45.CompensationRoots.SevenPlace
