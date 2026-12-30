import KSFullHeightColumn

namespace KSHeight
open KSSeed KSOuter KSDegree Finset
open scoped Matrix Manifold ContDiff
noncomputable section

open KSOuter.Atlas
variable {I B J : Type*} [Fintype B] [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J]

abbrev Rect (I J : Type*) := Matrix (Bits J) (Bits I) ℂ

namespace Data
variable (D : Data I B) (E : Data J B) (L M : Multiplier B)

theorem injectiveScore (t : Ambient B) (c : B → ℤ) (G : Pair → Rect I J)
    (p : ∀ u v, Differentiable ℂ (fun z => G z u v))
    (e : ∀ a z, G (z+displacement a)*total D.slots L (raise c a) (tracePoint t c z) =
      total E.slots M (raise c a) (tracePoint t c z)*G z)
    (n : ∃ u z, G z u (origin D.dual) ≠ 0) :
    D.score L t c ≤ E.score M t c := by
  rw [←D.levelRoot]
  apply E.cap M t c _ (fun z u => G z u (origin D.dual))
    (fun u => p u _) _ n
  intro a z
  funext v
  exact (congrArg (fun X : Rect I J => X v (origin D.dual)) (e a z).symm).trans
    (D.topColumn L t c (G (z+displacement a)) v a z)

theorem bound (t : Ambient B) (c : B → ℤ) (G : Pair → Rect I J)
    (p : ∀ u v, Differentiable ℂ (fun z => G z u v))
    (e : ∀ a z, G (z+displacement a)*total D.slots L (raise c a) (tracePoint t c z) =
      total E.slots M (raise c a) (tracePoint t c z)*G z)
    (n : ∃ z, Function.Injective (G z).mulVec)
    (d : test (induced L t c) = test (induced M t c)) :
    D.mass c ≤ E.mass c := by
  have k : ∃ u z, G z u (origin D.dual) ≠ 0 := by
    obtain ⟨z,h⟩ := n
    by_contra! a
    have y : (G z).mulVec (Pi.single (origin D.dual) 1) = (G z).mulVec 0 := by
      rw [Matrix.mulVec_single_one,Matrix.mulVec_zero]
      exact funext fun i => a i z
    have m := congrFun (h y) (origin D.dual)
    simp at m
  have g := D.injectiveScore E L M t c G p e k
  rw [score,score,d] at g
  omega

end Data

end
end KSHeight