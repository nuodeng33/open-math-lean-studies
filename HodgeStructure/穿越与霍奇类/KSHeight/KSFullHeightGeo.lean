import KSFullHeightHolomorphic

namespace KSHeight.Data
open KSSeed KSOuter KSOuter.Atlas
open scoped Matrix Manifold ContDiff
noncomputable section

variable {I J B : Type*} [Fintype B] [DecidableEq B]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (D : Data I B) (E : Data J B) (L M : Multiplier B)

def accepts (S : Shape I B) (t : Ambient B) : Prop :=
  ∃ f : ∀ x, MapFibre D.slots E.slots L M x,
    regular D.slots E.slots L M S t f ∧ Function.Injective (f (project t))

theorem rayTest (S : Shape I B) (t : Ambient B) (h : D.accepts E L M S t)
    (c : B → ℤ) (p : KSHeight.fixed S c) :
    D.score L t c ≤ E.score M t c := by
  obtain ⟨f,q,e⟩ := h
  choose G k using fun x => represent (f x)
  have hG := rayRegular _ _ _ _ _ _ f q G k c p
  let W := lifted D.slots E.slots L M G
  have a : Function.Injective (W t).mulVec := by
    apply liftInjective
    change Function.Injective (op (G (project t)))
    rw [k]
    exact e
  refine D.injectiveScore E L M t c (W ∘ tracePoint t c)
    (coverEntire _ _ _ _ _ _ _ hG) ?_ ?_
  · intro b z
    rw [Function.comp_apply,Function.comp_apply,tracePeriod]
    exact pullSquare _ _ _ _ _ _ _
  · have m := a.ne (show (Pi.single (origin D.dual) (1 : ℂ) : Atlas.Column I) ≠ 0 by
      intro r;have u := congrFun r (origin D.dual);simp at u)
    rw [Matrix.mulVec_single_one,Matrix.mulVec_zero] at m
    obtain ⟨u,b⟩ := Function.ne_iff.mp m
    refine ⟨u,0,?_⟩
    rw [Function.comp_apply,tracePoint,map_zero,add_zero]
    exact b

theorem boundOnCarrier (S : Shape I B) (t : Ambient B) (h : D.accepts E L M S t)
    (d : flat L) (e : flat M) (c : B → ℤ) (p : KSHeight.fixed S c) :
    D.mass c ≤ E.mass c := by
  have q := D.rayTest E L M S t h c p
  rw [score,score,d,e] at q
  omega

theorem profile (S : Shape I B) (T : Shape J B) (t v : Ambient B)
    (s : levelAt S t) (p : levelAt T v)
    (f : D.accepts E L M S t) (g : E.accepts D M L T v)
    (d : flat L) (e : flat M) (u : carrier S t = carrier T v)
    (c : B → ℤ) :
    (KSHeight.fixed S c ↔ KSHeight.fixed T c) ∧
    (KSHeight.fixed S c → D.mass c = E.mass c) := by
  have z := sameDirections s p u c
  refine ⟨z,fun b => le_antisymm (D.boundOnCarrier E L M S t f d e c b) ?_⟩
  exact E.boundOnCarrier D M L T v g e d c (z.mp b)

end
end KSHeight.Data