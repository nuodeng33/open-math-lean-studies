import KSFullTagComponents

namespace KSTag
open KSSeed KSOuter KSTorus
open scoped Matrix Manifold ContDiff
noncomputable section

open NineTable

def read (b : Bool) (s : Vertex) (r : KSGrid.All (extra b)) : Position b s :=
  (KSGrid.separate _ (KSGrid.shape s) r).1

def side (b k : Bool) (s : KSGrid.Shape) (r : KSGrid.All (extra b)) :=
  {x : Atlas.Base Four |
    observe b k s x = stamp b s (KSGrid.separate _ s r).1}

theorem baseSide (b k : Bool) (r : KSGrid.All (extra b)) (x : Atlas.Base Four) :
    x ∈ side b k .base r := rfl

theorem toFirst (b k : Bool) (r : KSGrid.All (extra b)) :
    side b k .both r ⊆ side b k .fst r := by
  intro x h
  change (first b k x,pivot b k x) = both b r at h
  have a : first b k x = label r.1 := (congrArg Prod.fst h).trans (readBoth b r).1
  exact Prod.ext a rfl

theorem toSecond (b k : Bool) (r : KSGrid.All (extra b)) :
    side b k .both r ⊆ side b k .snd r := by
  intro x h
  change (first b k x,pivot b k x) = both b r at h
  have a : tail b (first b k x,pivot b k x) = second b k x := by
    cases b
    · rfl
    exact recovery k x
  rw [h] at a
  exact Prod.ext rfl (a.symm.trans (readBoth b r).2)

def shrinks (b : Bool) (s t : Vertex) := ∀ r : KSGrid.All (extra b),
  region b s (read b s r) ⊆ region b t (read b t r)

theorem singleNesting (b : Bool) (e : Edge) :
    shrinks b (src e) (dst e) ∨ shrinks b (dst e) (src e) := by
  fin_cases e
  · exact Or.inl (toFirst b false)
  · exact Or.inl (toSecond b false)
  · exact Or.inl fun r _ _ => baseSide b false r _
  · exact Or.inl fun r _ _ => baseSide b false r _
  · exact Or.inl fun r _ _ => baseSide b false r _
  · exact Or.inl fun r _ _ => baseSide b false r _
  · exact Or.inr fun r _ _ => baseSide b false r _
  · exact Or.inr fun r _ _ => baseSide b false r _
  · exact Or.inr fun r _ _ => baseSide b false r _
  · exact Or.inr fun r _ _ => baseSide b false r _
  · exact Or.inr (toFirst b true)
  exact Or.inr (toSecond b true)

def inside (p q : KSGrid.Node) := ∀ r, sheet p (KSGrid.tag p r) ⊆ sheet q (KSGrid.tag q r)

theorem leftIncidence (s t i : Vertex) (e : shrinks false s t) :
    inside (s,i) (t,i) := fun r _ h => ⟨e r.1 h.1,h.2⟩

theorem rightIncidence (s t i : Vertex) (e : shrinks true s t) :
    inside (i,s) (i,t) := fun r _ h => ⟨h.1,e r.2 h.2⟩

theorem nesting {p q : KSGrid.Node} (h : KSGrid.Arrow p q) :
    inside p q ∨ inside q p := by
  cases h with
  | left e j => exact (singleNesting false e).imp (leftIncidence _ _ j) (leftIncidence _ _ j)
  | right e i => exact (singleNesting true e).symm.imp (rightIncidence _ _ i) (rightIncidence _ _ i)

end
end KSTag