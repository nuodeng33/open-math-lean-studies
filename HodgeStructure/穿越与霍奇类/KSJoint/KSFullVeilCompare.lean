import KSFullVeilQuotient

namespace KSVeil
open KSSeed KSOuter Finset
open scoped Matrix Manifold ContDiff
noncomputable section

open KSHeight

theorem singleBound (s t u v : Vertex) (x : Whole)
    (f : into s t u v 0 0 (full s t) (full u v) x)
    (c : Atlas.Eight → ℤ) (p : fixed (pair s t) c) (q : fixed (pair u v) c) :
    (KSHeight.source s t 0).mass c ≤ (KSHeight.source u v 0).mass c := by
  have h := Data.rayTest _ _ _ _ _ _ ((recognizes _ _ _ _ _ _ _ _ _).mp f) c p
  rw [Data.score,Data.score,rayDegree s t _ _ p,rayDegree u v _ _ q] at h
  omega

theorem uniqueType (s t u v : Vertex) (x y : Whole)
    (hx : Atlas.levelAt (pair s t) x) (hy : Atlas.levelAt (pair u v) y)
    (e : carrier (pair s t) x = carrier (pair u v) y)
    (f : into s t u v 0 0 (full s t) (full u v) x)
    (g : into u v s t 0 0 (full u v) (full s t) y) :
    s=u ∧ t=v := by
  refine identify s t u v 0 0 ?_
  intro c
  have d := sameDirections hx hy e c
  exact ⟨d,fun h => le_antisymm (singleBound _ _ _ _ x f c h (d.mp h))
      (singleBound _ _ _ _ y g c (d.mp h) h)⟩

theorem uniqueLabel (r u : KSTag.Records)
    (e : KSTag.sheet r.1 r.2 = KSTag.sheet u.1 u.2)
    (f : into r.1.1 r.1.2 u.1.1 u.1.2 0 0 (full r.1.1 r.1.2) (full u.1.1 u.1.2)
        (KSTag.base r.1 r.2))
    (g : into u.1.1 u.1.2 r.1.1 r.1.2 0 0 (full u.1.1 u.1.2) (full r.1.1 r.1.2)
        (KSTag.base u.1 u.2)) :
    r=u := by
  have j := uniqueType _ _ _ _ _ _ (KSTag.baseValid r.1 r.2)
    (KSTag.baseValid u.1 u.2)
    ((KSTag.baseSheet _ _).trans (e.trans (KSTag.baseSheet _ _).symm)) f g
  have q : r.1 = u.1 := Prod.ext j.1 j.2
  rcases r with ⟨p,r⟩
  rcases u with ⟨v,u⟩
  change p=v at q
  subst v
  exact congrArg (fun i : KSGrid.Component p => (⟨p,i⟩ : KSTag.Records)) (KSTag.exclusive p e)

end
end KSVeil