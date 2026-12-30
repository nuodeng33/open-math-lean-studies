import KSFullRestrictModule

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

def drop (k : Fin 6) (u : Stage S A X F) (q : V → M →ₗ[ℂ] W) (i : ℤ) (h : Ω ≤ Ψ) :
    values k u q i Ψ →ₛₗ[cut h] values k u q i Ω where
  toFun x := ⟨smaller h x.val,nearby h x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {I : Type} (O : I → Domain) (inc : ∀ j, O j ≤ Ω)
  (s : ∀ j, values k u q i (O j))

def agrees :=
  ∀ j l (z : V) (v : z ∈ above k (O j)) (w : z ∈ above k (O l)),
    (s j).val ⟨z,v⟩=(s l).val ⟨z,w⟩

theorem glue (e : ∀ y ∈ Ω, ∃ j, y ∈ O j) (m : agrees O s) :
    ∃! f : values k u q i Ω, ∀ j, drop k u q i (inc j) f=s j := by
  have p (x : above k Ω) : ∃ j, x.val ∈ above k (O j) :=
    e (planeMap k x.val) x.property
  choose j v using p
  let f : above k Ω → W := fun x => (s (j x)).val ⟨x.val,v x⟩
  have b (l : I) : smaller (inc l) f=(s l).val := by
    funext x
    exact m (j ⟨x.val,upper k (inc l) x.property⟩) l x.val _ _
  have r : extendsAt k u q i Ω f := by
    intro y h
    obtain ⟨l,t⟩ := e y h
    obtain ⟨L,a,d,x,w⟩ := (s l).property y t
    exact ⟨L,a.trans (inc l),d,x,(congrArg (smaller (k:=k) a) (b l)).trans w⟩
  refine ⟨⟨f,r⟩,fun l => Subtype.ext (b l),?_⟩
  intro g a
  apply Subtype.ext
  funext x
  exact congrFun (congrArg Subtype.val (a (j x))) ⟨x.val,v x⟩

end
end KSRestrict