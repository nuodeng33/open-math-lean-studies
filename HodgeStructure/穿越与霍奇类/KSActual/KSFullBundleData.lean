import KSFullSurfaceModels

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

/-- A genuine deck multiplier, independent of any Koszul or bar complex. -/
structure Bundle (G : Transport W) : Prop where
  law : KSTranslate.Action G
  hol : ∀ a, Morph (simple W) (simple W) (G a)

theorem flat : Bundle KSSurface.trivial :=
  ⟨⟨fun _ _ => rfl,fun _ _ _ _ => rfl⟩,fun _ => ⟨fun _ _ _ => rfl,fun h => h⟩⟩

theorem fibre [FiniteDimensional ℂ W] {U : KSDeck.System W} (T : KSPlane.Lift U) :
    Bundle (KSTranslate.fibre T) :=
  ⟨KSTranslate.fibreLaw T,(KSTranslate.whole T).hol⟩

theorem move (s t : Fin 6) (a : Bundle G) : Bundle (KSTranslate.rebase s t G) :=
  ⟨KSTranslate.baseAction s t a.law,
    fun b => KSTranslate.baseRegular b s t a.hol (KSTranslate.finite W)⟩

theorem zero : Native H G k Ω 0 := by
  refine ⟨fun _ _ => rfl,fun a z => (map_zero (G a z.val)).symm,?_⟩
  exact fun _ _ => ⟨fun _ => 0,Eventually.of_forall (fun _ => FiniteAt.constant 0),
    Eventually.of_forall (fun _ _ _ => rfl)⟩

theorem add {g f : above k Ω → W} (s : Native H G k Ω g) (t : Native H G k Ω f) :
    Native H G k Ω (g+f) := by
  constructor
  · intro z h
    rw [Pi.add_apply,s.vanishes z h,t.vanishes z h,zero_add]
  · intro a z
    rw [Pi.add_apply,s.deckLaw,t.deckLaw,Pi.add_apply,map_add]
  intro p l
  obtain ⟨u,h,y⟩ := s.regular p l
  obtain ⟨v,w,x⟩ := t.regular p l
  refine ⟨u+v,?_,?_⟩
  · filter_upwards [h,w] with z e b
    exact e.add b
  filter_upwards [y,x] with z a b j d
  rw [Pi.add_apply,a j d,b j d]
  rfl

end
end KSBundle