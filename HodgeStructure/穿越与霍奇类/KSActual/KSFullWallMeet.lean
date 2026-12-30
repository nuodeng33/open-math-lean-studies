import KSFullWallDisjoint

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

theorem intersection (a : Decomposition k b s A) (d : Decomposition k b t B)
    (i : Position b s) (j : Position b t) {n : ℤ}
    {f : ShiftedHom (a.parts.obj i) (d.parts.obj j) n} (h : f≠0) :
    (region b s i ∩ region b t j).Nonempty :=
  Classical.byContradiction (fun m => h (separate a d i j m f))

theorem localHit (a : Decomposition k b s A) (d : Decomposition k b t B)
    (i : Position b s) (j : Position b t) {n : ℤ}
    (f : ShiftedHom (a.parts.obj i) (d.parts.obj j) n)
    (a₀ : ∀ p, KSProbe.seen k p f ↔ planeMap k p ∈ region b s i ∩ region b t j)
    (h : f≠0) : ∃ p, KSProbe.seen k p f := by
  obtain ⟨x,m⟩ := intersection a d i j h
  obtain ⟨p,rfl⟩ := onto k x
  exact ⟨p,(a₀ p).mpr m⟩

end
end KSWall