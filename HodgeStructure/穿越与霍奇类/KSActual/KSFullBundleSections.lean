import KSFullBundleData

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

theorem scale (b : Bundle G) {g : above k Ω → W} (h : Native H G k Ω g)
    (r : functions Ω) : Native H G k Ω (r • g) := by
  constructor
  · intro z t
    change (includeAt k Ω r).val z • g z=0
    rw [h.vanishes z t,smul_zero]
  · intro a z
    change (includeAt k Ω r).val (deck a z) • g (deck a z)=
      G a z.val ((includeAt k Ω r).val z • g z)
    rw [invariant,h.deckLaw,(b.hol a).scales]
  intro p v
  obtain ⟨x,t,u⟩ := h.regular p v
  let f := KSSections.extend (above k Ω) (includeAt k Ω r).val
  refine ⟨fun z => f z • x z,?_,?_⟩
  · filter_upwards [t,(above k Ω).isOpen.mem_nhds v] with z y d
    exact FiniteAt.scale ((includeAt k Ω r).property z d) y
  filter_upwards [u] with z e d l
  change (includeAt k Ω r).val ⟨z,d⟩ • g ⟨z,d⟩=f z • x z
  rw [e d l,show f z=_ from KSSections.inside _ _ d]

def sections (k : Fin 6) (H : Set V) (b : Bundle G) (Ω : Domain) :
    Submodule (functions Ω) (above k Ω → W) where
  carrier := {g | Native H G k Ω g}
  zero_mem' := zero
  add_mem' := add
  smul_mem' r _ h := scale b h r

theorem small (e : Ω ≤ Ψ) {g : above k Ψ → W} (h : Native H G k Ψ g) :
    Native H G k Ω (smaller e g) := by
  refine ⟨fun x => h.vanishes ⟨x.val,upper k e x.property⟩,
    fun a x => h.deckLaw a ⟨x.val,upper k e x.property⟩,?_⟩
  intro p t
  obtain ⟨f,u,v⟩ := h.regular p (upper k e t)
  exact ⟨f,u,v.mono (fun _ m w => m (upper k e w))⟩

def drop (k : Fin 6) (H : Set V) (b : Bundle G) (h : Ω ≤ Ψ) :
    sections k H b Ψ →ₛₗ[cut h] sections k H b Ω where
  toFun x := ⟨smaller h x.val,small h x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end
end KSBundle