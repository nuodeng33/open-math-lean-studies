import KSFullPairsEvidence

namespace KSPairs
open KSLane KSRidge
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSBlock (defaultD)
variable {A A' B' C' : Type} [AddCommGroup A] [AddCommGroup A']
  [AddCommGroup B'] [AddCommGroup C']

variable (D : A →+ A) (E : B' →+ B') (L : C' →+ C')
    (f : A →+ B') (g : B' →+ C')

/-- A boundary among degree-one additive maps. -/
def boundary := ∃ h : A →+ B', ∀ x, f x=E (h x)-h (D x)

theorem leftClosed (a : boundary D E f) (e : signed E L g) :
    KSLane.null D L (g.comp f) := by
  obtain ⟨h,r⟩ := a
  refine ⟨-(g.comp h),fun x => ?_⟩
  have u : g (E (h x)) = -L (g (h x)) := eq_neg_of_add_eq_zero_right (e _)
  rw [AddMonoidHom.comp_apply,r,map_sub,u,AddMonoidHom.neg_apply,
    AddMonoidHom.neg_apply,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,map_neg,sub_eq_add_neg]

theorem rightClosed (e : signed D E f) (a : boundary E L g) :
    KSLane.null D L (g.comp f) := by
  obtain ⟨h,r⟩ := a
  refine ⟨h.comp f,fun x => ?_⟩
  have u : E (f x) = -f (D x) := eq_neg_of_add_eq_zero_left (e _)
  rw [AddMonoidHom.comp_apply,r,u,map_neg,sub_neg_eq_add,
    AddMonoidHom.comp_apply,AddMonoidHom.comp_apply]

theorem both (a : signed D E f) (b : signed E L g)
    (e : ¬KSLane.null D L (g.comp f)) :
    ¬boundary D E f ∧ ¬boundary E L g :=
  ⟨fun h => e (leftClosed _ _ _ _ _ h b),fun h => e (rightClosed _ _ _ _ _ a h)⟩

end
end KSPairs