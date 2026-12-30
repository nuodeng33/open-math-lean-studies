import KSFullRawDescendRead

namespace KSRawDescend
open CategoryTheory Opposite KSOctet KSFlex KSRawGerm
open scoped Matrix Manifold ContDiff
noncomputable section

open TopCat.Presheaf (stalk germ)
open CategoryTheory.Limits
variable {R : Type} [CommRing R] {z : space}
    (φ : R →+* Local z) {Ω Ψ : Opened} (M : PresheafOfModules.{0} functionsOn)
variable {E : Type} [AddCommGroup E] [Module R E]

/-- A collection of additive maps on neighbourhoods compatible with restriction,
and linear over the fixed coefficient homomorphism at the germ. -/
structure Actions where
  take : ∀ {O : Opened}, z ∈ O → M.obj (op O) →+ E
  restrict : ∀ {O P : Opened} (e : O ≤ P) (h : z ∈ O) (x : M.obj (op P)),
    take h (M.map (homOfLE e).op x) = take (e h) x
  linear : ∀ {O : Opened} (h : z ∈ O) (x : M.obj (op O)) (r : functionsOn.obj (op O))
    (s : R), φ s=toLocal h r → take h (r • x)=s • take h x

open TopologicalSpace (OpenNhds)
variable {φ M} (a : Actions (E:=E) φ M)

def against : Cocone ((OpenNhds.inclusion z).op ⋙ M.presheaf) where
  pt := AddCommGrpCat.of E
  ι :=
    { app := fun O => AddCommGrpCat.ofHom (a.take (unop O).property)
      naturality := by
        intro O P f
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro x
        exact a.restrict ((OpenNhds.inclusion z).map f.unop).le (unop P).property x }

def joined : stalk M.presheaf z ⟶ AddCommGrpCat.of E :=
  colimit.desc _ (against a)

theorem valueAt (h : z ∈ Ω) (x : M.obj (op Ω)) :
    joined a (KSRawGerm.image φ M h x) = a.take h x := by
  have e := colimit.ι_desc (against a) (op ⟨Ω,h⟩)
  exact congrArg (fun f => (AddCommGrpCat.Hom.hom f) x) e

def move : fibre φ M →ₗ[R] E where
  toFun := fun x => joined a x
  map_add' x y := map_add (joined a).hom x y
  map_smul' := by
    intro r x
    obtain ⟨Ω,h,f,u,e,rfl⟩ := KSRawGerm.simultaneous φ M r x
    change joined a (r • KSRawGerm.image φ M h u) = r • joined a (KSRawGerm.image φ M h u)
    rw [← KSRawGerm.germSmul φ M h f u r e.symm,valueAt a h (f • u),valueAt a h u]
    exact a.linear h u f r e.symm

theorem read (h : z ∈ Ω) (x : M.obj (op Ω)) :
    move a (KSRawGerm.image φ M h x)=a.take h x :=
  valueAt a h x

end
end KSRawDescend