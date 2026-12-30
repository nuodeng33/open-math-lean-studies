import KSFullTagSlope

namespace KSTag
open KSSeed KSOuter KSTorus
open scoped Matrix Manifold ContDiff
noncomputable section

open scoped KSOuter.Atlas

abbrev Records := Σ p, KSGrid.Component p

theorem identified (r u : Records)
    (a : KSHeight.Joint r.1.1 r.1.2 → Pair) (b : KSHeight.Joint u.1.1 u.1.2 → Pair)
    (L M : Atlas.Multiplier Atlas.Eight) (h : KSHeight.flat L) (k : KSHeight.flat M)
    (e : sheet r.1 r.2 = sheet u.1 u.2)
    (f : KSHeight.into r.1.1 r.1.2 u.1.1 u.1.2 a b L M (base r.1 r.2))
    (g : KSHeight.into u.1.1 u.1.2 r.1.1 r.1.2 b a M L (base u.1 u.2)) :
    r=u := by
  have j := KSHeight.separate _ _ _ _ a b L M h k _ _ (baseValid r.1 r.2)
    (baseValid u.1 u.2) ((baseSheet _ _).trans (e.trans (baseSheet _ _).symm)) f g
  have q : r.1 = u.1 := Prod.ext j.1 j.2
  rcases r with ⟨p,r⟩
  rcases u with ⟨v,u⟩
  change p=v at q
  subst v
  exact congrArg (fun s : KSGrid.Component p => (⟨p,s⟩ : Records)) (exclusive p e)

theorem scalar (p : KSGrid.Node) (r : KSGrid.Component p)
    (a : KSHeight.Joint p.1 p.2 → Pair) (L : Atlas.Multiplier Atlas.Eight)
    (f : ∀ x, Atlas.EndFibre (KSHeight.factors p.1 p.2 a) L x)
    (h : Atlas.holomorphicOn (KSHeight.factors p.1 p.2 a) L (pair p.1 p.2) (base p r) f) :
    ∃ c : ℂ, ∀ y ∈ sheet p r,
      ∀ z : (Atlas.bundle (KSHeight.factors p.1 p.2 a) L).Fiber y, f y z = c • z := by
  rw [←baseSheet p r]
  exact (Atlas.allComponents _ _ _ (baseValid p r) a L).2.2.2.1 f h

theorem integral : (∑ p, ∑ _r : actual p, KSGrid.branchRank p.1 p.2) = 7784628224 := by
  rw [←KSGrid.allRanks,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact Fintype.sum_equiv (atlas p).symm _ _ (fun _ => rfl)

theorem geometry :
    Nat.card (Σ p, actual p) = 71651844 ∧
    (∀ p, Nat.card (actual p) = KSGrid.branchSize p.1 p.2) ∧
    (∀ (p : KSGrid.Node) (x : Atlas.Base Atlas.Eight), x ∈ full p →
       ∃! r, x ∈ sheet p r) ∧
    (∀ p q, KSGrid.Arrow p q → ∀ u v, (sheet p u ∩ sheet q v).Nonempty ↔
       ∃ r, KSGrid.tag p r = u ∧ KSGrid.tag q r = v) ∧
    (∀ f, proper f → closed f → sum f < 0) ∧
    (∑ p, ∑ _r : actual p, KSGrid.branchRank p.1 p.2) = 7784628224 :=
  ⟨number,branchSize,uniqueTag,fun _ _ h => incident h,negative,integral⟩

end
end KSTag