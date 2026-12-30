import KSFullTagLevel

namespace KSTag
open KSSeed KSOuter KSTorus
open scoped Matrix Manifold ContDiff
noncomputable section

theorem recoverZero (k : Bool) (x : Ambient Four) (h : first true k x = 0) :
    second true k x = 0 ↔ pivot true k x = 0 := by
  rw [←recovery,h,sub_zero]
  exact ⟨fun e => twiceEqual _ _ (e.trans (zero_add _).symm),fun e => by rw [e,zero_add]⟩

theorem noDelta (b k : Bool) (s : KSGrid.Shape) (x : Ambient Four) :
    test b k s (fun u => u=0) x ↔ observe b k s x = 0 := by
  cases s
  · simp [test,selects,observe]
  · simp [test,selects,observe,Prod.ext_iff]
  · simp [test,selects,observe,Prod.ext_iff]
  cases b
  · simp [test,selects,observe,pivot,Prod.ext_iff]
  rw [Prod.ext_iff]
  simp only [test,selects,observe,Prod.fst_zero,Prod.snd_zero,
    true_implies]
  exact and_congr_right (recoverZero _ _)

theorem liftMembership (b : Bool) (s : Vertex) (x t : Ambient Four) :
    (vertex b s).onSupport t x ↔
      observe b (kind s) (KSGrid.shape s) x = observe b (kind s) (KSGrid.shape s) t := by
  rw [Shape.onSupport,drawn b s (fun u => u=0),noDelta,subtract,sub_eq_zero]

theorem inView (b : Bool) (s : Vertex) (x t : Ambient Four)
    (h : (vertex b s).onSupport t x) :
    view b s (Atlas.project x) = view b s (Atlas.project t) := by
  have p := (liftMembership b s _ _).mp h
  change observe _ _ _ (quotient ∘ x) = observe _ _ _ (quotient ∘ t)
  rw [mapped,mapped,p]

theorem correction (b k : Bool) (s : KSGrid.Shape) (x t : Ambient Four)
    (h : observe b k s (Atlas.project x) = observe b k s (Atlas.project t)) :
    ∃ w, Atlas.project w = Atlas.project x ∧ observe b k s w = observe b k s t := by
  let r := observe b k s (x-t)
  have v : Prod.map quotient quotient r = 0 := by
    unfold r
    rw [←mapped]
    have d : quotient ∘ (x-t) = Atlas.project x - Atlas.project t :=
      funext fun i => map_sub quotient (x i) (t i)
    rw [d,subtract,h,sub_self]
  let z := sectionAt b k s r
  have p : Atlas.project z = 0 := by
    change quotient ∘ sectionAt b k s r = 0
    rw [sectionMap,v,sectionZero]
  refine ⟨x-z,?_,?_⟩
  · funext i
    change quotient (x i-z i) = quotient (x i)
    rw [map_sub,show quotient (z i) = 0 from congrFun p i,sub_zero]
  rw [subtract,show z = sectionAt b k s r from rfl,retract]
  unfold r
  rw [normalized,subtract,sub_sub_cancel]

theorem onLeaf (b : Bool) (s : Vertex) (p : Atlas.Base Four) (t : Ambient Four) :
    p ∈ Atlas.leaf (vertex b s) t ↔ view b s p = view b s (Atlas.project t) := by
  constructor
  · rintro ⟨x,rfl⟩
    exact inView b s _ _ ((vertex b s).inSupport t x)
  intro h
  have k := Atlas.returns (Atlas.central p)
  obtain ⟨w,r,e⟩ := correction b (kind s) (KSGrid.shape s) (Atlas.chart p p) t (by
    rw [k]
    exact h)
  rw [←k,←r]
  exact Atlas.onLeaf _ _ _ ((liftMembership b s _ _).mpr e)

end
end KSTag