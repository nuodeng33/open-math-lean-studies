import KSFullSquaresFinal
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
import Mathlib.Algebra.Homology.DerivedCategory.Fractions

namespace KSExtZero
open CategoryTheory CategoryTheory.Limits Opposite KSSite KSProjection
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSValuation (atLift fibre imageRep atGerm)
open scoped KSProbe
variable (k : Fin 6) (U : Domain) (M : Sheaves) {N : Sheaves} {Ω Ψ : Domain} {p : V}

/-- A section belongs when its germ vanishes at every point outside U.
The quantifier runs over all lifts and is independent of choosing a local section. -/
def terms (O : (TopologicalSpace.Opens space)ᵒᵖ) : Submodule (KSSite.analytic.obj.obj O) (M.val.obj O) where
  carrier := {x | ∀ p : V, ∀ h : planeMap k p ∈ unop O,
    planeMap k p ∉ U → KSValuation.image k p M h x=0}
  zero_mem' := fun p h _ =>
    map_zero (TopCat.Presheaf.germ M.val.presheaf (unop O) (planeMap k p) h).hom
  add_mem' := by
    intro x y a b p h e
    exact (map_add (TopCat.Presheaf.germ M.val.presheaf (unop O) (planeMap k p) h).hom
      x y).trans ((congrArg₂ (·+·) (a p h e) (b p h e)).trans (zero_add _))
  smul_mem' := by
    intro c x a p h e
    exact (KSValuation.germSmul k p M h c x).trans
      (by rw [a p h e,smul_zero])

theorem smaller (e : Ω ⟶ Ψ) (h : planeMap k p ∈ Ω) (x : M.val.obj (op Ψ)) :
    KSValuation.image k p M h (M.val.map e.op x)=
      KSValuation.image k p M (e.le h) x :=
  TopCat.Presheaf.germ_res_apply M.val.presheaf e _ h x

def pre : PresheafOfModules.Submodule M.val where
  obj := terms k U M
  map := by
    intro O P e x t
    change M.val.map e x ∈ terms k U M P
    intro p h v
    exact (smaller k M e.unop h x).trans (t p _ v)

def sub : SheafOfModules.Submodule M where
  toSubmodule := pre k U M
  isSheaf := by
    intro O x t p h v
    obtain ⟨L,e,a,b⟩ := t (planeMap k p) h
    have d : M.val.map e.op x ∈ terms k U M (op L) := a
    exact (smaller k M e b x).symm.trans (d p b v)

def extend := (sub k U M).toSheafOfModules
def incl : extend k U M ⟶ M := (sub k U M).ι

instance injects : Mono (incl k U M) := inferInstanceAs (Mono (sub k U M).ι)

end
end KSExtZero