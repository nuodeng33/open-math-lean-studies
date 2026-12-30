import KSFullIsolateCut

namespace KSIsolate
open CategoryTheory Opposite Filter Topology KSProjection KSPieces
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSPlane (Δ shift)
open KSPresent (staysOut)
open scoped Classical
variable {I : Type} {H : Set V} {C : I → Set V} {k : Fin 6} {p : V}

open KSNative (Native)
open KSBundle (Bundle sections geometric)
open KSInvariant (functions)
open scoped KSRestrict KSSite
variable {W : Type} [AddCommGroup W] [Module ℂ W] {G : KSTranslate.Transport W}
    {Ω : Domain} {H' : Set V}

variable (k : Fin 6) (e : Pieces H C) (b : Bundle G) (i : I)

include e in
def inc (Ω : Domain) :
    sections k (C i) b Ω →ₗ[functions Ω] sections k H b Ω where
  toFun x := ⟨x.val,extend e i x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include e in
def proj (Ω : Domain) :
    sections k H b Ω →ₗ[functions Ω] sections k (C i) b Ω where
  toFun x := ⟨mask (C i) x.val,part e i x.property⟩
  map_add' x y := by
    apply Subtype.ext
    funext z
    change mask (C i) (x.val+y.val) z=mask (C i) x.val z+mask (C i) y.val z
    by_cases h : z.val ∈ C i
    · simp only [mask,ite_eq_left h,Pi.add_apply]
    simp only [mask,ite_eq_right h,add_zero]
  map_smul' r x := by
    apply Subtype.ext
    funext z
    change mask (C i) ((r • x).val) z=
      (KSInvariant.includeAt k Ω r).val z • mask (C i) x.val z
    by_cases h : z.val ∈ C i
    · rw [mask,mask,ite_eq_left h,ite_eq_left h]
      rfl
    rw [mask,mask,ite_eq_right h,ite_eq_right h,smul_zero]

include e in
def injection : geometric k (C i) b ⟶ geometric k H b where
  val :=
    { app := fun O => by
        let w := ModuleCat.ofHom (R:=↥(functions (unop O)))
          (X:=↥(sections k (C i) b (unop O))) (Y:=↥(sections k H b (unop O)))
          (inc k e b i (unop O))
        exact w
      naturality := by
        intro O P t
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        rfl }

include e in
def projection : geometric k H b ⟶ geometric k (C i) b where
  val :=
    { app := fun O => by
        let w := ModuleCat.ofHom (R:=↥(functions (unop O)))
          (X:=↥(sections k H b (unop O))) (Y:=↥(sections k (C i) b (unop O)))
          (proj k e b i (unop O))
        exact w
      naturality := by
        intro O P t
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        rfl }

end
end KSIsolate