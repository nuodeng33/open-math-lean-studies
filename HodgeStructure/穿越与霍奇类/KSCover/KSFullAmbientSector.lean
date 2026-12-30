import KSFullAmbientPlaces

namespace KSAmbient
open Filter Topology
open scoped Matrix Manifold ContDiff
open scoped KSOuter.Atlas
noncomputable section

open KSSeed KSOuter KSTag NineTable

def band (e : Edge) : Fin 6 := if e.val < 6 then 4 else 5
def matchesBand (s : Vertex) (k : Fin 6) : Prop := zone s=k ∨ KSGrid.shape s = .base

theorem fits (e : Edge) : matchesBand (src e) (band e) ∧ matchesBand (dst e) (band e) := by
  fin_cases e <;> constructor <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem bandTest (b : Bool) (s : Vertex) (w : Position b s) (x : KSPatch.D)
    (h : x ∈ region b s w) (k : Fin 6) (p : scope b k x) (a : matchesBand s k) :
    ∀ᶠ z in 𝓝 (0:KSGerm.V),
      KSPatch.sectionAt b k x z ∈ region b s w ↔ locus s z := by
  rcases a with rfl|u
  · exact sectionTest b s w x h p
  have m := (KSPatch.sectionAnalytic b k x).continuous.continuousAt (x:=0)
  rw [ContinuousAt,KSPatch.sectionCentre] at m
  filter_upwards [m.eventually (occupied _ _ _ _ h)] with z v
  rw [v,atZone]
  simp [locus,restrictions,u,selects]

def indexEdge (j : Vertex) : Edge := if kind j then 6 else 0

theorem indexed (j : Vertex) : band (indexEdge j) = zone j := by
  fin_cases j <;> rfl

theorem spanning (b : Bool) (j : Vertex) :
    shrinks b (KSLive.apex (indexEdge j)) j := by
  fin_cases j
  · exact fun r _ _ => baseSide b false r _
  · exact fun r _ _ => baseSide b false r _
  · exact toFirst b false
  · exact toFirst b true
  · exact toSecond b true
  · exact toSecond b false
  · exact fun _ => Set.Subset.rfl
  exact fun _ => Set.Subset.rfl

def station (b : Bool) (j : Vertex) (r : KSGrid.All (KSTag.extra b)) :=
  KSLive.center b (indexEdge j) r

theorem selected (b : Bool) (j : Vertex) (r : KSGrid.All (KSTag.extra b)) :
    station b j r ∈ region b j (KSTag.read b j r) :=
  spanning b j r (exactView _ _ _)

def active (b : Bool) (e : Edge) (x : KSPatch.D) :=
  if e.val < 6 then begins b x else ends b x

theorem acts (b : Bool) (e : Edge) (x : KSPatch.D) (h : KSLive.check b e x) :
    scope b (band e) x ∧ active b e x := by
  rw [KSLive.check] at h
  rw [band,active]
  split
  · rename_i k
    rw [ite_eq_left k] at h
    exact ⟨h.1,KSAmbient.before _ _ h.2.2.2⟩
  rename_i k
  rw [ite_eq_right k] at h
  exact ⟨h.1,afterEnd _ _ h.2.2.2⟩

theorem placed (b : Bool) (j : Vertex) (r : KSGrid.All (KSTag.extra b)) :
    scope b (zone j) (station b j r) := by
  rw [←indexed]
  exact (acts _ _ _ (KSLive.centreCheck b (indexEdge j) r)).1

end
end KSAmbient