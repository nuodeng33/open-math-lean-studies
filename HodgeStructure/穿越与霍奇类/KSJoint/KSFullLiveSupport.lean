import KSFullLiveNegative

namespace KSLive
open KSSeed KSOuter
open scoped Matrix Manifold ContDiff
noncomputable section

open scoped KSOuter.Atlas KSTag
open KSHeight
open KSVeil

def describes (r : KSTag.Records) : Prop :=
    let p := r.1
    let b := r.2
    ContMDiffVectorBundle ω (Atlas.Column (Joint p.1 p.2))
      (model p).Fiber 𝓘(ℂ,Whole) ∧
    (∀ x, Module.finrank ℂ ((model p).Fiber x) = 2^(4-2*level p.1)*2^(4-2*level p.2)) ∧
    (∀ i y x, (model p).coordChange i y x =
      Atlas.operator (multiplier.value (Atlas.change i y x) (Atlas.chart i x) •
        tensorRows p.1 p.2 (Atlas.change i y x) (Atlas.chart i x))) ∧
    admissible p b ∧
    KSHeight.flat (twist p.1 p.2 (KSTag.base p b)) ∧
    (∀ f : ∀ x, Atlas.EndFibre (F p) (L p) x,
      Atlas.holomorphicOn (F p) (L p) (pair p.1 p.2) (KSTag.base p b) f →
      ∃ c : ℂ, ∀ y ∈ KSTag.sheet p b, ∀ z : (model p).Fiber y, f y z = c • z) ∧
    (∀ u : KSTag.Records, KSTag.sheet p b = KSTag.sheet u.1 u.2 →
       accepts r u → accepts u r → r=u)

def present (p : KSGrid.Node) (u : KSTag.actual p) :=
  ∃ r, u=KSTag.index p r ∧ describes ⟨p,r⟩

theorem assigned (p : KSGrid.Node) (u : KSTag.actual p) : present p u := by
  obtain ⟨r,rfl⟩ := KSTag.indexOnto p u
  exact ⟨r,rfl,KSVeil.all _⟩

def attributed (p q : KSGrid.Node) (u : KSTag.actual p) (v : KSTag.actual q) :=
  present p u ∧ present q v ∧ witnessed p q u v

theorem incidence (p q : KSGrid.Node) (u : KSTag.actual p) (v : KSTag.actual q) :
    attributed p q u v ↔ KSGrid.Arrow p q ∧ (u.val ∩ v.val).Nonempty :=
  ⟨fun h => (across _ _ _ _).mp h.2.2, fun h =>
     ⟨assigned _ _,assigned _ _,(across _ _ _ _).mpr h⟩⟩

def respects (W : KSTag.Selection) :=
  ∀ p q u v, attributed p q u v → W p u = true → W q v = true

theorem cut (W : KSTag.Selection) (a : KSTag.proper W) (h : respects W) :
    KSTag.sum W < 0 := by
  refine negative _ a fun p q u v e => ?_
  exact h _ _ _ _ ⟨assigned _ _,assigned _ _,e⟩

theorem all :
    Nat.card (Σ p, KSTag.actual p) = 71651844 ∧
    (∀ p u, present p u) ∧
    (∀ p q u v, attributed p q u v ↔ KSGrid.Arrow p q ∧ (u.val ∩ v.val).Nonempty) ∧
    (∀ W, KSTag.proper W → respects W → KSTag.sum W < 0) ∧
    (∑ p, ∑ _r : KSTag.actual p, KSGrid.branchRank p.1 p.2) = 7784628224 :=
  ⟨KSTag.number,assigned,incidence,cut,KSTag.integral⟩

end
end KSLive