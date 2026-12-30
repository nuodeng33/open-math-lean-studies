import KSFullTravel

namespace KSFull.Gauge
open KSClifford KSClifford.System KSEnergy KSElliptic MeasureTheory Filter Topology
noncomputable section

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}
    {L : X → Type*} [∀ x, Fintype (L x)] {s : ℝ} {Cnn A E V : Type*}
    [Ring A] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (G : Gauge μ L s Cnn A E V)

/-- Local analytical assumptions at one connection at one frame.
Only a derivative and two sets of linear data occur here. -/
structure Analysis (c : Cnn) (p q a : VR) where
  derivative : PairDeriv Route E V
  strict : HasStrictFDerivAt (G.equation c q a) derivative (center p q a,0,0)
  firstData : LinearData μ (first derivative)
  secondData : LinearData μ (second derivative)

variable [μ.IsOpenPosMeasure] [CompleteSpace E] [CompleteSpace V]

theorem smallChanges {c : Cnn} {p q a : VR} (f : (fibre ℝ).frame p q a)
    (v : (fibre ℝ).valid p q a) (hc : G.YM c p q a) (P : G.Analysis c p q a) :
    ∃ ψ : Route → E × E, ψ (center p q a) = 0 ∧ Tendsto ψ (𝓝 (center p q a)) (𝓝 0) ∧
      (∀ᶠ r in 𝓝 (center p q a), G.equation c q a (r,ψ r) = 0) ∧
       ∀ᶠ z in 𝓝 (center p q a,0,0), G.equation c q a z = 0 ↔ ψ z.1 = z.2 :=
  jointOpen P.strict (fun _ => rfl) P.firstData P.secondData (G.origin f v hc)

def endpoint (x y b : VR) (c' : Cnn) :=
   (fibre ℝ).frame x y b ∧ (fibre ℝ).valid x y b ∧
   ((fibre ℝ).metric x y b).PosDef ∧ G.YM c' x y b ∧
   HasValue μ (fun t => intensity ((fibre ℝ).metric x y b) (G.field c' t)) (4096000*s)

attribute [local irreducible] KSEnergy.faithful

omit [CompleteSpace E] [CompleteSpace V] in
theorem verifyEnd {c : Cnn} {p q a x y : VR} (f : (fibre ℝ).frame p q a)
    (v : (fibre ℝ).valid p q a) (hc : G.YM c p q a)
    (r : Route) (h : arranged q a x y r) (g : rightMetrics q a r) (w : E × E)
    (hw : G.equation c q a (r,w) = 0) :
    G.endpoint x y (terminal r) (G.bothChanges c q a r w) := by
  obtain ⟨z,t⟩ := G.travel f v hc _ h g _ hw
  have b := h.2.2.2.1
  refine ⟨b,t,(fibre ℝ).definite b t,z,?_⟩
  exact (calibration (F:=G.field _) (L:=L) (G.periods _) b t.1 (G.skew _)).mp z

theorem openPeriod {c : Cnn} {p q a : VR} (f : (fibre ℝ).frame p q a)
    (v : (fibre ℝ).valid p q a) (hc : G.YM c p q a) (P : G.Analysis c p q a) :
    ∃ U ∈ 𝓝 (p,q), ∀ x y, (x,y) ∈ U → (fibre ℝ).orthonormal x y →
      ∃ b : VR, ∃ c' : Cnn, G.endpoint x y b c' := by
  obtain ⟨ψ,_,_,e,_⟩ := G.smallChanges f v hc P
  have t := e.and (nearValid f v)
  obtain ⟨U,hU,h⟩ := (fibre ℝ).openTurns p q a f.1 f.2.1 f.2.2.1 f.2.2.2 _ t
  refine ⟨U,hU,?_⟩
  intro x y hxy z
  obtain ⟨⟨w,g⟩,r⟩ := h x y hxy z
  exact ⟨_,_,G.verifyEnd f v hc _ (design f z r) g _ w⟩

end
end KSFull.Gauge
