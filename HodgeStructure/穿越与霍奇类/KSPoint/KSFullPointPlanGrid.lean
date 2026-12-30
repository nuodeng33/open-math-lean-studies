import KSFullPointPlanSimultaneous

namespace KSPointPlan
open KSTag KSSeed
open scoped Matrix Manifold ContDiff
noncomputable section

open KSOuter (Vertex)
open KSGrid (Labels Node shape)
open KSOuter.Atlas (Base Eight)
open KSOctet (space)
open KSVisibleProduct (join subset)
open scoped KSTag

def sites (r : Labels) : space := (location false r.1,location true r.2)

theorem visits (r : Labels) (p : Node) :
    sites r ∈ subset p (index p (KSGrid.tag p r)) :=
  ⟨regionAt false r.1 p.1,regionAt true r.2 p.2⟩

theorem allParts (p : Node) (u : actual p) : ∃ r, sites r ∈ subset p u := by
  obtain ⟨a,rfl⟩ := indexOnto p u
  obtain ⟨r,rfl⟩ := KSGrid.onto p a
  exact ⟨r,visits r p⟩

theorem coface (p q : Node) (u : actual p) (v : actual q) (t : KSGrid.Arrow p q)
    (h : (u.val ∩ v.val).Nonempty) : ∃ r, sites r ∈ subset p u ∩ subset q v := by
  obtain ⟨a,rfl⟩ := indexOnto p u
  obtain ⟨b,rfl⟩ := indexOnto q v
  obtain ⟨r,rfl,rfl⟩ := (incident t a b).mp h
  exact ⟨r,visits r p,visits r q⟩

def source : Node := (6,7)
theorem minimum : KSGrid.height source=0 := by decide

abbrev count : ℕ := 16777216

theorem size : Fintype.card Labels=count := by
  simp [Labels,KSGrid.All,count]

theorem sourceSize : Fintype.card (actual source)=count := by
  rw [←Nat.card_eq_fintype_card,branchSize]
  rfl

theorem injective : Function.Injective sites := by
  intro r t e
  have h := visits r source
  rw [e] at h
  exact indexInj source (KSVisibleProduct.unique source _ _ _ h (visits t source))

end
end KSPointPlan