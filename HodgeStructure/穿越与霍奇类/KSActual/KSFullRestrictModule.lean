import KSFullRestrictImage

namespace KSRestrict
open CategoryTheory Opposite KSProjection KSInvariant KSDown
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSRegular (Model)
open TopologicalSpace (Opens)
open KSTranslate (Transport)
open KSLevel (Weight)
open KSSite (space functionsOn Sheaves)
variable {M W : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup W] [Module ℂ W]
    {S : Model M} {A : Weight M} {X : V → M →+ M} {F : Transport M}
    {k : Fin 6} {Ω Ψ Θ : Domain} {u : Stage S A X F} {q : V → M →ₗ[ℂ] W}
    {i : ℤ}

scoped instance applies (k : Fin 6) (Ω : Domain) (W : Type)
    [AddCommGroup W] [Module ℂ W] : Module (functions Ω) (above k Ω → W) :=
  Module.compHom _ ((KSSections.ring (above k Ω)).subtype.comp (includeAt k Ω))

theorem readAdd (q : V → M →ₗ[ℂ] W) (x y : fixed k Ω u i) :
    reads q (x+y)=reads q x + reads q y := by
  funext z
  exact map_add (q z.val) (x.val.val z) (y.val.val z)

theorem readScale (q : V → M →ₗ[ℂ] W) (x : fixed k Ω u i) (r : functions Ω) :
    reads q (r • x)=r • reads q x := by
  funext z
  exact map_smul (q z.val) (r.val (point k z)) (x.val.val z)

def values (k : Fin 6) (u : Stage S A X F) (q : V → M →ₗ[ℂ] W) (i : ℤ)
    (Ω : Domain) : Submodule (functions Ω) (above k Ω → W) where
  carrier := {g | extendsAt k u q i Ω g}
  zero_mem' := by
    have e : reads q (0 : fixed k Ω u i)=0 := funext fun z => map_zero (q z.val)
    exact e ▸ localReadout q (0 : fixed k Ω u i)
  add_mem' := by
    intro g f r t y h
    obtain ⟨L,l,v,x,m⟩ := r y h
    obtain ⟨O,o,w,z,n⟩ := t y h
    refine ⟨L ⊓ O,inf_le_of_left_le l,⟨v,w⟩,
      KSDown.restrict inf_le_left x + KSDown.restrict inf_le_right z,?_⟩
    rw [readAdd,←readsSmaller,←readsSmaller,←m,←n]
    rfl
  smul_mem' := by
    intro r f t y h
    obtain ⟨L,l,v,x,m⟩ := t y h
    refine ⟨L,l,v,cut l r • x,?_⟩
    rw [readScale,←m]
    rfl

def readLinear (k : Fin 6) (u : Stage S A X F) (q : V → M →ₗ[ℂ] W) (i : ℤ)
    (Ω : Domain) : fixed k Ω u i →ₗ[functions Ω] values k u q i Ω where
  toFun x := ⟨reads q x,localReadout q x⟩
  map_add' x y := Subtype.ext (readAdd q x y)
  map_smul' r x := Subtype.ext (readScale q x r)

end
end KSRestrict