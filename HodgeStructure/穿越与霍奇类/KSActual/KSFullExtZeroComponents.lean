import KSFullExtZeroStalk

namespace KSExtZero
open CategoryTheory CategoryTheory.Limits Opposite KSSite KSProjection
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSValuation (atLift fibre imageRep atGerm)
open scoped KSProbe
variable (k : Fin 6) (U : Domain) (M : Sheaves) {N : Sheaves} {Ω Ψ : Domain} {p : V}


theorem of_stalks (f g : M ⟶ N)
    (h : ∀ p, (atLift k p).map f=(atLift k p).map g) : f=g := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro O
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply TopCat.Presheaf.section_ext ((SheafOfModules.toSheaf.{0} KSSite.analytic).obj N)
    (unop O) (f.val.app O x) (g.val.app O x)
  intro y t
  obtain ⟨p,rfl⟩ := KSProjection.onto k y
  have a : KSValuation.act k p f=KSValuation.act k p g := h p
  exact (atGerm k p f t x).symm.trans
    ((congrArg (fun u : fibre k p M ⟶ fibre k p N => u (KSValuation.image k p M t x))
      a).trans (atGerm k p g t x))

theorem vanishes (f : extend k U M ⟶ N)
    (h : ∀ p, planeMap k p ∈ U → IsZero ((atLift k p).obj N)) : f=0 := by
  apply of_stalks k
  intro p
  by_cases a : planeMap k p ∈ U
  · exact (h p a).eq_of_tgt _ _
  exact (outside k U M a).eq_of_src _ _

end
end KSExtZero