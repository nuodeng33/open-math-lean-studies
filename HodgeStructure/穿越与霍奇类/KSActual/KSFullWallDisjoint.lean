import KSFullWallSupport

namespace KSWall
open CategoryTheory CategoryTheory.Limits KSProjection KSPieces KSRoof
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSValuation (atLift)
open KSComponent (Decomposition)
open KSSite (Sheaves)
open KSTag (Position region)
open KSOuter (Vertex)
open KSConvey (Ambient vertex)
open KSRealize (native)
open KSBundle (Bundle geometric)
open KSPresent (staysOut)
open HomologicalComplex
open scoped KSSite
variable {k : Fin 6} {b : Bool} {s t : Vertex} {A B : Ambient}

/-- Derived orthogonality in all shifts for disjoint components. -/
theorem separate (a : Decomposition k b s A) (d : Decomposition k b t B)
    (i : Position b s) (j : Position b t)
    (h : ¬ (region b s i ∩ region b t j).Nonempty) {n : ℤ}
    (f : ShiftedHom (a.parts.obj i) (d.parts.obj j) n) : f=0 := by
  obtain ⟨W,m,q,G,r,u,e⟩ := a.presented
  obtain ⟨Z,l,y,F,v,p,w⟩ := d.presented
  revert f
  rw [e i,w j]
  intro f
  apply shifted k (complement d j) (A:=native k (physical k b s i) r u)
    (B:=native k (physical k b t j) v p) _ _ f
  · intro x hx
    have hh : planeMap k x ∈ region b t j := Classical.byContradiction hx
    exact term r u (a.absent i) (fun z => h ⟨planeMap k x,z,hh⟩)
  intro x t
  exact term v p (d.absent j) t

end
end KSWall