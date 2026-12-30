import KSFullClassesDetect

namespace KSClasses
open KSLevel
open scoped Matrix Manifold ContDiff
noncomputable section

variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
    {A : Weight M} {B : Weight N} {C : Weight P}
    {D : M →+ M} {E : N →+ N} {L : P →+ P}
    (a : KSLevel.Complex A D) (b : KSLevel.Complex B E) (c : KSLevel.Complex C L)

variable {N' : Type} [AddCommGroup N'] [Module ℂ N']
    {B' : Weight N'} {E' : N' →+ N'} (b' : KSLevel.Complex B' E')
    {f : M →+ N} {g : N →+ P} {f' : M →+ N'} {g' : N' →+ P}
    (u : Arrow A B D E f) (v : Arrow B C E L g)
    (u' : Arrow A B' D E' f') (v' : Arrow B' C E' L g')

theorem same (i : ℤ) {t : M →+ P} (r : Hom A C 1 t)
    (h : KSLane.between D L (g.comp f) (g'.comp f') t) :
    joined a b c u v i = joined a b' c u' v' i := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective (boundaries a i) x
  change joined a b c u v i (cls a i y) = joined a b' c u' v' i (cls a i y)
  rw [entry,entry,equality]
  refine ⟨t y.val,?_,?_⟩
  · rw [add_sub_cancel_right]
    exact r.degree i _ y.property.1
  have w := h y.val
  rw [y.property.2,map_zero,add_zero] at w
  exact w

theorem cancels (i : ℤ) {t : M →+ P} (r : Hom A C 1 t)
    (h : KSLane.between D L (g.comp f) (g'.comp f') t) :
    (induced b c v (i+1)).comp (induced a b u i) -
      (induced b' c v' (i+1)).comp (induced a b' u' i) = 0 :=
  sub_eq_zero.mpr (same a b c b' u v u' v' i r h)

end
end KSClasses