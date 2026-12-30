import KSFullBundleSections

namespace KSBundle
open Filter Topology KSProjection KSRegular KSNative KSInvariant
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSRegular (Model)
open TopologicalSpace (Opens)
open KSTranslate (Transport)
open KSLevel (Weight)
open KSPlane (Δ shift)
open KSPin (defined)
open KSRestrict (reads smaller)
open scoped KSRestrict
open KSDown (Stage)
variable {M W : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup W] [Module ℂ W]
    {S : Model M} {A : Weight M} {X : V → M →+ M} {F : Transport M}
    {k : Fin 6} {Ω Ψ Θ : Domain} {u : Stage S A X F} {q : V → M →ₗ[ℂ] W}
    {i : ℤ}
variable {H : Set V} {G : Transport W}
open KSSite (space functionsOn Sheaves)
open CategoryTheory Opposite

variable {I : Type} {b : Bundle G} (O : I → Domain) (inc : ∀ j, O j ≤ Ω)
  (s : ∀ j, sections k H b (O j))

def agrees :=
  ∀ j l (z : V) (v : z ∈ above k (O j)) (w : z ∈ above k (O l)),
    (s j).val ⟨z,v⟩=(s l).val ⟨z,w⟩

theorem nativeOfLocal {g : above k Ω → W} (e : ∀ y ∈ Ω, ∃ j, y ∈ O j)
    (r : ∀ j, smaller (inc j) g=(s j).val) : Native H G k Ω g := by
  constructor
  · intro z v
    obtain ⟨j,t⟩ := e (planeMap k z.val) z.property
    exact (congrFun (r j) ⟨z.val,t⟩).trans ((s j).property.vanishes _ v)
  · intro a z
    obtain ⟨j,t⟩ := e (planeMap k z.val) z.property
    let x : above k (O j) := ⟨z.val,t⟩
    exact (congrFun (r j) (deck a x)).trans (((s j).property.deckLaw a x).trans
      (congrArg (G a z.val) (congrFun (r j) x).symm))
  intro p v
  obtain ⟨j,t⟩ := e (planeMap k p) v
  obtain ⟨x,u,y⟩ := (s j).property.regular p t
  refine ⟨x,u,?_⟩
  filter_upwards [y,(above k (O j)).isOpen.mem_nhds (membership.mpr t)] with z l c d f
  exact (congrFun (r j) ⟨z,c⟩).trans (l c f)

theorem glue (e : ∀ y ∈ Ω, ∃ j, y ∈ O j) (m : agrees O s) :
    ∃! f : sections k H b Ω, ∀ j, drop k H b (inc j) f=s j := by
  have p (x : above k Ω) : ∃ j, x.val ∈ above k (O j) :=
    e (planeMap k x.val) x.property
  choose j v using p
  let f : above k Ω → W := fun x => (s (j x)).val ⟨x.val,v x⟩
  have a (l : I) : smaller (inc l) f=(s l).val := by
    funext x
    exact m (j ⟨x.val,upper k (inc l) x.property⟩) l x.val _ _
  refine ⟨⟨f,nativeOfLocal O inc s e a⟩,fun l => Subtype.ext (a l),?_⟩
  intro g t
  apply Subtype.ext
  funext x
  exact congrFun (congrArg Subtype.val (t (j x))) ⟨x.val,v x⟩

end
end KSBundle