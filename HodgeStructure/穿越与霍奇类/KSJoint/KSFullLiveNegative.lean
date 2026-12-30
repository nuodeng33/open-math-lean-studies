import KSFullLiveGraph

namespace KSLive
open KSLocal KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSSeed KSOuter KSTag

def witnessed (p q : KSGrid.Node) (u : KSTag.actual p) (v : KSTag.actual q) :=
  ∃ x ∈ u.val ∩ v.val, LocalEdge p q x

theorem across (p q : KSGrid.Node) (u : KSTag.actual p) (v : KSTag.actual q) :
    witnessed p q u v ↔ KSGrid.Arrow p q ∧ (u.val ∩ v.val).Nonempty := by
  constructor
  · rintro ⟨x,h,e⟩
    exact ⟨projects e,x,h⟩
  rintro ⟨a,h⟩
  obtain ⟨s,rfl⟩ := indexOnto p u
  obtain ⟨t,rfl⟩ := indexOnto q v
  obtain ⟨r,rfl,rfl⟩ := (incident a s t).mp h
  exact along a r

def closed (W : KSTag.Selection) :=
  ∀ p q u v, witnessed p q u v → W p u = true → W q v = true

theorem equivalent (W : KSTag.Selection) : closed W ↔ KSTag.closed W := by
  constructor
  · exact fun h p q e u v x => h _ _ _ _ ((across _ _ _ _).mpr ⟨e,x⟩)
  intro h p q u v e
  obtain ⟨a,k⟩ := (across _ _ _ _).mp e
  exact h _ _ a u v k

theorem negative (W : KSTag.Selection) (p : KSTag.proper W) (h : closed W) :
    KSTag.sum W < 0 :=
  KSTag.negative W p ((equivalent W).mp h)

end
end KSLive