import KSFullProjectionLocal

namespace KSProjection
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSPlane (Δ shift)
open KSPatch (D W)
open KSOuter
open KSSections (Open)
variable {k s t : Fin 6}

abbrev Domain := TopologicalSpace.Opens D

def above (k : Fin 6) (Ω : Domain) : Open :=
  ⟨planeMap k ⁻¹' (Ω : Set D),Ω.isOpen.preimage (localPlane k).continuous⟩

variable {Ω Ψ : Domain} {U : Open}

theorem membership {z : V} : z ∈ above k Ω ↔ planeMap k z ∈ Ω := Iff.rfl

theorem upper (k : Fin 6) (h : Ω ≤ Ψ) : above k Ω ≤ above k Ψ :=
  fun _ p => h p

def image (k : Fin 6) (U : Open) : Domain :=
  ⟨planeMap k '' (U : Set V),(localPlane k).isOpenMap _ U.isOpen⟩

theorem enclosed (k : Fin 6) (U : Open) : U ≤ above k (image k U) :=
  fun z p => ⟨z,p,rfl⟩

def point (k : Fin 6) {Ω : Domain} (x : above k Ω) : Ω := ⟨planeMap k x.val,x.property⟩

theorem surjects (k : Fin 6) (Ω : Domain) : Function.Surjective (point (Ω:=Ω) k) := by
  intro y
  obtain ⟨z,h⟩ := onto k y.val
  exact ⟨⟨z,membership.mpr (h.symm ▸ y.property)⟩,Subtype.ext h⟩

def deck (a : Δ) (x : above k Ω) : above k Ω :=
  ⟨shift a x.val,membership.mpr (by rw [KSPlane.orbit];exact x.property)⟩

theorem same (a : Δ) (x : above k Ω) : point k (deck a x)=point k x :=
  Subtype.ext (KSPlane.orbit _ _ _)

theorem free (x y : above k Ω) : point k x = point k y ↔ ∃! a, deck a x = y := by
  rw [Subtype.ext_iff]
  change planeMap k x.val=planeMap k y.val ↔ _
  rw [KSPlane.torsor k]
  simp only [Subtype.ext_iff,deck]

end
end KSProjection