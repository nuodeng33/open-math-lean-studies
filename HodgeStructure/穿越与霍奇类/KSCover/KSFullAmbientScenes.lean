import KSFullAmbientSector

namespace KSAmbient
open Filter Topology
open scoped Matrix Manifold ContDiff
open scoped KSOuter.Atlas
noncomputable section

open KSSeed KSOuter KSTag NineTable Filter Topology

def scene (b : Bool) (e : Edge) (j : Vertex) (x y : KSPatch.D) (z : U) :=
  let domain := KSPatch.sectionAt b (band e) x z.1
  let other := KSPatch.sectionAt (!b) (zone j) y z.2
  if b then Sum.elim other domain else Sum.elim domain other

def includes (p : KSGrid.Node) (r : KSGrid.Labels)
    (u : Atlas.Base Atlas.Eight) := u ∈ sheet p (KSGrid.tag p r)

def localShape (j : Vertex) (s : Vertex) (z : U) :=
  locus s z.1 ∧ locus j z.2

def left (e : Edge) (j : Vertex) (r : KSGrid.Labels) (x y : KSPatch.D) :=
  KSLive.check false e x ∧ active false e x ∧
  KSPatch.localChart false (band e) x ∧ KSPatch.localChart true (zone j) y ∧
  (∀ᶠ z in 𝓝 (0:U),
   (includes (src e,j) r (scene false e j x y z) ↔ localShape j (src e) z) ∧
   (includes (dst e,j) r (scene false e j x y z) ↔ localShape j (dst e) z))

def right (e : Edge) (j : Vertex) (r : KSGrid.Labels) (x y : KSPatch.D) :=
  KSLive.check true e x ∧ active true e x ∧
  KSPatch.localChart true (band e) x ∧ KSPatch.localChart false (zone j) y ∧
  (∀ᶠ z in 𝓝 (0:U),
   (includes (j,dst e) r (scene true e j x y z) ↔ localShape j (dst e) z) ∧
   (includes (j,src e) r (scene true e j x y z) ↔ localShape j (src e) z))

theorem arranged (b : Bool) (e : Edge) (j : Vertex)
    (r : KSGrid.All (KSTag.extra b)) (t : KSGrid.All (KSTag.extra (!b))) :
    let x := KSLive.center b e r
    let y := station (!b) j t
    ∀ᶠ z in 𝓝 (0:U),
      (KSPatch.sectionAt b (band e) x z.1 ∈ region b (src e) (KSTag.read b (src e) r) ↔
        locus (src e) z.1) ∧
      (KSPatch.sectionAt b (band e) x z.1 ∈ region b (dst e) (KSTag.read b (dst e) r) ↔
        locus (dst e) z.1) ∧
      (KSPatch.sectionAt (!b) (zone j) y z.2 ∈ region (!b) j (KSTag.read (!b) j t) ↔
        locus j z.2) := by
  have a := KSLive.choices b e r
  have c := (acts _ _ _ (KSLive.centreCheck b e r)).1
  have u : Tendsto Prod.fst (𝓝 (0:U)) (𝓝 0) := continuous_fst.continuousAt.tendsto
  have v : Tendsto Prod.snd (𝓝 (0:U)) (𝓝 0) := continuous_snd.continuousAt.tendsto
  exact (u.eventually (bandTest _ _ _ _ a.1 _ c (fits e).1)).and
    ((u.eventually (bandTest _ _ _ _ a.2 _ c (fits e).2)).and
     (v.eventually (sectionTest _ _ _ _ (selected _ _ _) (placed _ _ _))))

theorem front (e : Edge) (j : Vertex) (r : KSGrid.Labels) :
    left e j r (KSLive.center false e r.1) (station true j r.2) := by
  have p := KSLive.centreCheck false e r.1
  refine ⟨p,(acts _ _ _ p).2,KSPatch.chart _ _ _,KSPatch.chart _ _ _,?_⟩
  filter_upwards [arranged false e j r.1 r.2] with z a
  exact ⟨and_congr a.1 a.2.2,and_congr a.2.1 a.2.2⟩

theorem back (e : Edge) (j : Vertex) (r : KSGrid.Labels) :
    right e j r (KSLive.center true e r.2) (station false j r.1) := by
  have p := KSLive.centreCheck true e r.2
  refine ⟨p,(acts _ _ _ p).2,KSPatch.chart _ _ _,KSPatch.chart _ _ _,?_⟩
  filter_upwards [arranged true e j r.2 r.1] with z a
  exact ⟨(and_congr a.2.2 a.2.1).trans and_comm,(and_congr a.2.2 a.1).trans and_comm⟩

end
end KSAmbient