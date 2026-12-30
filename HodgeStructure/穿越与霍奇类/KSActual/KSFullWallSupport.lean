import KSFullRoofGlobal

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
variable {W : Type} [AddCommGroup W] [Module ℂ W] {G : KSTranslate.Transport W}

/-- The complement downstairs is open, by openness and surjectivity
of the period projection. -/
def complement (d : Decomposition k b t B) (j : Position b t) : Domain :=
  ⟨(region b t j)ᶜ,by
    have h : IsOpen (planeMap k ⁻¹' (region b t j)ᶜ) :=
      isOpen_iff_mem_nhds.mpr (fun x m => d.absent j x m)
    have w := (localPlane k).isOpenMap _ h
    rw [Set.image_preimage_eq _ (onto k)] at w
    exact w⟩

theorem term {H : Set V} {p : V} (r : Bundle G) (i : ℤ) (h : staysOut H) (e : p ∉ H)
    (j : ℤ) : IsZero ((atLift k p).obj ((native k H r i).X j)) := by
  by_cases a : j=i
  · subst j
    exact (KSPresent.emptyStalk r (h p e)).of_iso ((atLift k p).mapIso
      (singleObjXSelf (ComplexShape.up ℤ) i (geometric k H r)))
  exact (atLift k p).map_isZero (isZero_single_obj_X (ComplexShape.up ℤ) i _ j a)

end
end KSWall