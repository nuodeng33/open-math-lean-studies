import KSFullStages

namespace KSFull.Gauge
open KSClifford KSClifford.System KSEnergy KSElliptic MeasureTheory Filter Topology
noncomputable section

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}
    {L : X → Type*} [∀ x, Fintype (L x)] {s : ℝ} {Cnn A E V : Type*}
    [Ring A] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (G : Gauge μ L s Cnn A E V)

def arranged (q a x y : VR) (r : Route) :=
    (fibre ℝ).frame q a (firstNormal r) ∧
    (fibre ℝ).frame a (common r) (firstExit r) ∧
    (fibre ℝ).frame a (common r) (secondNormal r) ∧
    (fibre ℝ).frame x y (terminal r) ∧
    (fibre ℝ).metric a (common r) (firstExit r) = (fibre ℝ).metric q a (firstNormal r) ∧
    (fibre ℝ).metric x y (terminal r) = (fibre ℝ).metric a (common r) (secondNormal r)

theorem design {p q a x y : VR} (f : (fibre ℝ).frame p q a)
    (xy : (fibre ℝ).orthonormal x y) (h : (fibre ℝ).turns a q x y) :
    arranged q a x y ((fibre ℝ).rays a q x y) := by
  obtain ⟨aa,bb,cc,dd,h1,h2⟩ := h
  have t1 := (fibre ℝ).normalized aa
  have t2 := (fibre ℝ).normalized bb
  have t3 := (fibre ℝ).normalized cc
  have t4 := (fibre ℝ).normalized dd
  have e1 := (fibre ℝ).orbitMetric aa bb h1
  have e2 := (fibre ℝ).orbitMetric dd cc h2
  simp only [(fibre ℝ).unitFixed f.1.2.1,(fibre ℝ).unitFixed f.2.1,
      (fibre ℝ).unitFixed xy.1,(fibre ℝ).unitFixed xy.2.1] at t1 t2 t3 t4 e1 e2
  exact ⟨t1,t2,t3,t4,e1,e2.symm⟩

def firstChange (c : Cnn) (q a : VR) (u : E) :=
    G.action c ((fibre ℝ).rotation q a) u

def bothChanges (c : Cnn) (q a : VR) (r : Route) (w : E × E) :=
    G.action (G.firstChange c q a w.1) ((fibre ℝ).rotation a (common r)) w.2

def equation (c : Cnn) (q a : VR) (t : Route × E × E) : V × V :=
  (G.residual (G.firstChange c q a t.2.1) ((fibre ℝ).invPlane (firstNormal t.1)),
   G.residual (G.bothChanges c q a t.1 t.2) ((fibre ℝ).invPlane (secondNormal t.1)))

variable [μ.IsOpenPosMeasure]

theorem origin {c : Cnn} {p q a : VR} (f : (fibre ℝ).frame p q a)
    (v : (fibre ℝ).valid p q a) (hc : G.YM c p q a) :
    G.equation c q a (center p q a,0,0) = 0 := by
  obtain ⟨w,z⟩ := G.cycleFirst f v hc
  obtain ⟨h,_,k⟩ := unitsAt f
  simp only [equation,bothChanges,firstChange,G.neutral,h,k,(G.splitYM _ _ _ _).mp w |>.2,
    (G.splitYM _ _ _ _).mp z |>.2]
  rfl

theorem travel {c : Cnn} {p q a x y : VR} (f : (fibre ℝ).frame p q a)
    (v : (fibre ℝ).valid p q a) (hc : G.YM c p q a)
    (r : Route) (h : arranged q a x y r) (g : rightMetrics q a r) (w : E × E)
    (hw : G.equation c q a (r,w) = 0) :
    G.YM (G.bothChanges c q a r w) x y (terminal r) ∧
    (fibre ℝ).valid x y (terminal r) := by
  obtain ⟨h1,h2,h3,h4,e1,e2⟩ := h
  have z1 : G.YM (G.firstChange c q a w.1) q a (firstNormal r) :=
    G.reset w.1 ((fibre ℝ).rotateThree f).1 (G.cycleFirst f v hc).1 (congrArg Prod.fst hw)
  have z2 := G.rotate h1 g.1 z1 h2 e1
  have z3 : G.YM (G.bothChanges c q a r w) a (common r) (secondNormal r) :=
    G.reset w.2 h2 z2 (congrArg Prod.snd hw)
  exact ⟨G.rotate h3 g.2 z3 h4 e2,by rw [valid,e2]; exact g.2⟩

end
end KSFull.Gauge
