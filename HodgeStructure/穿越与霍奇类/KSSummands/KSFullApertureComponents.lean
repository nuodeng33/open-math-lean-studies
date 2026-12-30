import KSFullApertureStalk

namespace KSAperture
open CategoryTheory CategoryTheory.Limits Opposite
open scoped Matrix Manifold ContDiff
noncomputable section

open KSOctet (space Sheaves)
open scoped KSRealStalk KSOctet KSSlit
variable (U : Domain) (M : Sheaves) {N : Sheaves} {Ω Ψ : Domain} {p : space}


theorem of_stalks (f g : M ⟶ N)
    (h : ∀ p, (atLift p).map f=(atLift p).map g) : f=g := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro O
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply TopCat.Presheaf.section_ext ((SheafOfModules.toSheaf.{0} KSOctet.analytic).obj N)
    (unop O) (f.val.app O x) (g.val.app O x)
  intro p t
  have a : act p f=act p g := h p
  exact (KSSlit.atGerm (scalar p) f t x).symm.trans
    ((congrArg (fun u : fibre p M ⟶ fibre p N => u (image p M t x))
      a).trans (KSSlit.atGerm (scalar p) g t x))

theorem vanishes (f : extend U M ⟶ N)
    (h : ∀ p, p ∈ U → IsZero ((atLift p).obj N)) : f=0 := by
  apply of_stalks
  intro p
  by_cases a : p ∈ U
  · exact (h p a).eq_of_tgt _ _
  exact (outside U M a).eq_of_src _ _

end
end KSAperture