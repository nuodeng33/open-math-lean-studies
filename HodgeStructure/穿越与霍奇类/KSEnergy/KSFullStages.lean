import KSFullGauge

namespace KSFull.Gauge
open KSClifford KSClifford.System KSEnergy KSElliptic MeasureTheory Filter Topology
noncomputable section

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}
    {L : X → Type*} [∀ x, Fintype (L x)] {s : ℝ} {Cnn A E V : Type*}
    [Ring A] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (G : Gauge μ L s Cnn A E V)

/-- The five ray slots are the first normal, the first outgoing
normal, the second incoming normal, the terminal normal, and the
common second axis of the intermediate plane. -/
abbrev Route := Rays Axis

def center (p q a : VR) : Route := (p,q,q,a,p)
def firstNormal (r : Route) := (fibre ℝ).unit r.1
def firstExit (r : Route) := (fibre ℝ).unit r.2.1
def secondNormal (r : Route) := (fibre ℝ).unit r.2.2.1
def terminal (r : Route) := (fibre ℝ).unit r.2.2.2.1
def common (r : Route) := (fibre ℝ).unit r.2.2.2.2

def rightMetrics (q a : VR) (r : Route) :=
   (fibre ℝ).valid q a (firstNormal r) ∧ (fibre ℝ).valid a (common r) (secondNormal r)

theorem unitsAt {p q a : VR} (f : (fibre ℝ).frame p q a) :
   firstNormal (center p q a) = p ∧ common (center p q a) = p ∧
    secondNormal (center p q a) = q :=
  ⟨(fibre ℝ).unitFixed f.1.1,(fibre ℝ).unitFixed f.1.1,(fibre ℝ).unitFixed f.1.2.1⟩

theorem nearValid {p q a : VR} (f : (fibre ℝ).frame p q a) (v : (fibre ℝ).valid p q a) :
    ∀ᶠ r in 𝓝 (center p q a), rightMetrics q a r := by
  have hk : 0 < (fibre ℝ).dot p p := by rw [f.1.1]; norm_num
  have hj : 0 < (fibre ℝ).dot q q := by rw [f.1.2.1]; norm_num
  let o := center p q a
  have h1 : ContinuousAt firstNormal o := (fibre ℝ).unitAt (x:=Prod.fst)
     continuous_fst.continuousAt hk
  have h2 : ContinuousAt common o := by
    apply (fibre ℝ).unitAt (x:=fun r : Route => r.2.2.2.2)
    · fun_prop
    exact hk
  have h3 : ContinuousAt secondNormal o := by
    apply (fibre ℝ).unitAt (x:=fun r : Route => r.2.2.1)
    · fun_prop
    exact hj
  obtain ⟨r1,r2,r3⟩ := unitsAt f
  obtain ⟨g,e⟩ := (fibre ℝ).rotateThree f
  obtain ⟨_,u⟩ := (fibre ℝ).rotateThree g
  have y : (fibre ℝ).valid q a (firstNormal o) := by
    change (fibre ℝ).valid q a (firstNormal (center p q a))
    rw [r1,valid,e]
    exact v
  have z : (fibre ℝ).valid a (common o) (secondNormal o) := by
    change (fibre ℝ).valid a (common (center p q a)) (secondNormal (center p q a))
    rw [r2,r3,valid,u,e]
    exact v
  exact ((fibre ℝ).nearby (continuousAt_const (y:=q)) (continuousAt_const (y:=a)) h1 y).and
    ((fibre ℝ).nearby (continuousAt_const (y:=a)) h2 h3 z)

variable [μ.IsOpenPosMeasure]
attribute [local irreducible] KSEnergy.faithful

theorem rotate {c : Cnn} {p q a x y b : VR} (f : (fibre ℝ).frame p q a)
    (v : (fibre ℝ).valid p q a) (h : G.YM c p q a) (e : (fibre ℝ).frame x y b)
    (k : (fibre ℝ).metric x y b = (fibre ℝ).metric p q a) :
    G.YM c x y b := by
  exact sameMetric (F:=G.field c) (L:=L) (G.periods c) f v.1 (G.skew c) h e k

theorem cycleFirst {c : Cnn} {p q a : VR} (f : (fibre ℝ).frame p q a)
    (v : (fibre ℝ).valid p q a) (h : G.YM c p q a) :
    G.YM c q a p ∧ G.YM c a p q := by
  obtain ⟨g,e⟩ := (fibre ℝ).rotateThree f
  obtain ⟨l,z⟩ := (fibre ℝ).rotateThree g
  exact ⟨G.rotate f v h g e,G.rotate f v h l (z.trans e)⟩

end
end KSFull.Gauge
