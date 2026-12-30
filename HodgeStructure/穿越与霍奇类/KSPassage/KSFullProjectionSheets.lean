import KSFullProjectionOpens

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

variable {Ω Ψ : Domain} {U L : Open} {z : V}

/-- One sheet of the lattice covering above an open subset of the torus. -/
structure Sheet (k : Fin 6) (Ω : Domain) (U : Open) : Prop where
  bound : U ≤ above k Ω
  inject : Set.InjOn (planeMap k) (U : Set V)
  full : ∀ y ∈ Ω, ∃ z ∈ U, planeMap k z = y

theorem localSheet (k : Fin 6) (h : z ∈ U) :
    ∃ L : Open, z ∈ L ∧ L ≤ U ∧ Sheet k (image k L) L := by
  obtain ⟨E,o,p,m⟩ := (localPlane k).isLocallyInjective z
  let L : Open := ⟨E,o⟩ ⊓ U
  exact ⟨L,⟨p,h⟩,inf_le_right,enclosed k L,
    fun _ x _ y a => m x.1 y.1 a,fun _ a => a⟩

theorem Sheet.restrict (h : Sheet k Ω U) (e : Ψ ≤ Ω) :
    Sheet k Ψ (U ⊓ above k Ψ) := by
  refine ⟨inf_le_right,fun _ x _ y a => h.inject x.1 y.1 a,?_⟩
  intro y w
  obtain ⟨x,t,rfl⟩ := h.full y (e w)
  exact ⟨x,⟨t,w⟩,rfl⟩

def Sheet.up (h : Sheet k Ω U) (z : U) : above k Ω := ⟨z.val,h.bound z.property⟩

theorem Sheet.decompose (h : Sheet k Ω U) (x : above k Ω) :
    ∃! r : Δ × U, deck r.1 (h.up r.2) = x := by
  obtain ⟨z,w,e⟩ := h.full (planeMap k x.val) x.property
  obtain ⟨a,f,_⟩ := (KSPlane.torsor k _ _).mp e
  refine ⟨(a,⟨z,w⟩),Subtype.ext f,?_⟩
  rintro ⟨b,y⟩ s
  have n : shift b y.val = x.val := congrArg Subtype.val s
  have d : planeMap k y.val = planeMap k z :=
    (KSPlane.orbit k b y.val).symm.trans ((congrArg (planeMap k) n).trans e.symm)
  have i : y=⟨z,w⟩ := Subtype.ext (h.inject y.property w d)
  subst y
  exact Prod.ext (KSPlane.unique b a z (n.trans f.symm)) rfl

end
end KSProjection