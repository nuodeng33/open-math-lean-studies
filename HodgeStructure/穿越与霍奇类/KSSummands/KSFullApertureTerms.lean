import KSFullApertureExact

namespace KSAperture
open CategoryTheory CategoryTheory.Limits Opposite
open scoped Matrix Manifold ContDiff
noncomputable section

open KSOctet (space Sheaves)
open scoped KSRealStalk KSOctet KSSlit
variable (U : Domain) (M : Sheaves) {N : Sheaves} {Ω Ψ : Domain} {p : space}

/-- A section belongs when its germ vanishes at every point outside U.
Vanishing is checked at every product point. -/
def terms (O : (TopologicalSpace.Opens space)ᵒᵖ) : Submodule (KSOctet.analytic.obj.obj O) (M.val.obj O) where
  carrier := {x | ∀ p : space, ∀ h : p ∈ unop O,
    p ∉ U → image p M h x=0}
  zero_mem' := fun p h _ =>
    map_zero (TopCat.Presheaf.germ M.val.presheaf (unop O) (p) h).hom
  add_mem' := by
    intro x y a b p h e
    exact (map_add (TopCat.Presheaf.germ M.val.presheaf (unop O) (p) h).hom
      x y).trans ((congrArg₂ (·+·) (a p h e) (b p h e)).trans (zero_add _))
  smul_mem' := by
    intro c x a p h e
    exact (KSSlit.germSmul (scalar p) M h c x (KSFlex.toLocal h c) rfl).trans
      (by change KSFlex.toLocal h c • image p M h x=0; rw [a p h e,smul_zero])

theorem smaller (e : Ω ⟶ Ψ) (h : p ∈ Ω) (x : M.val.obj (op Ψ)) :
    image p M h (M.val.map e.op x)=
      image p M (e.le h) x :=
  TopCat.Presheaf.germ_res_apply M.val.presheaf e _ h x

def pre : PresheafOfModules.Submodule M.val where
  obj := terms U M
  map := by
    intro O P e x t
    change M.val.map e x ∈ terms U M P
    intro p h v
    exact (smaller M e.unop h x).trans (t p _ v)

def sub : SheafOfModules.Submodule M where
  toSubmodule := pre U M
  isSheaf := by
    intro O x t p h v
    obtain ⟨L,e,a,b⟩ := t (p) h
    have d : M.val.map e.op x ∈ terms U M (op L) := a
    exact (smaller M e b x).symm.trans (d p b v)

def extend := (sub U M).toSheafOfModules
def incl : extend U M ⟶ M := (sub U M).ι

instance injects : Mono (incl U M) := inferInstanceAs (Mono (sub U M).ι)

end
end KSAperture