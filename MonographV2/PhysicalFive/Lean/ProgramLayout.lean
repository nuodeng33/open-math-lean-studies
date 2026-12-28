import ProgramLines

/-! A layout is chosen once over U. At every multiplication both vectors
of raw input weights are analytic on U, including their zero entries. -/
namespace MF25.OrdinaryGauge.AnalyticProgram
open StructureCompetition Physical45 Physical45.Weights Marks45 Polynomial
open Set Filter Topology
open scoped Polynomial ContDiff
noncomputable section
set_option maxRecDepth 5600
set_option maxHeartbeats 1250000


variable {U : Set Ambient} {n : ℕ} {S : Ambient → Bank n}
  {b : Ambient → ℝ} {p q : Ambient → ℝ[X]}


def Controls (U : Set Ambient) (w : Ambient → Fin n → ℝ) : Prop :=
  ∀ Q ∈ U, AnalyticAt ℝ w Q

inductive Fixed (U : Set Ambient) : {n : ℕ} → (Ambient → Bank n) → Prop
  | start : Fixed U (fun _ => ![1,X])
  | nextGate {n : ℕ} {S : Ambient → Bank n} {T : Ambient → Bank (n+1)}
      (v w : Ambient → Fin n → ℝ) (hv : Controls U v) (hw : Controls U w)
      (prev : Fixed U S)
      (step_eq : ∀ x ∈ U, T x = Fin.cons (line (S x) (v x) * line (S x) (w x)) (S x)) :
      Fixed U T

def AnalyticLine (U : Set Ambient) (S : Ambient → Bank n) (p : Ambient → ℝ[X]) : Prop :=
  ∃ w : Ambient → Fin n → ℝ, Controls U w ∧ ∀ Q ∈ U, line (S Q) (w Q) = p Q

def Layout (U : Set Ambient) (p f g : Ambient → ℝ[X]) : Prop :=
  ∃ R : Ambient → Bank 8, Fixed U R ∧ AnalyticLine U R f ∧ AnalyticLine U R g ∧
    AnalyticLine U (fun Q => Fin.cons (f Q * g Q) (R Q)) p

theorem controls_of_smooth {w : Ambient → Fin n → ℝ} (ho : IsOpen U) (hw : Smooth U w) :
    Controls U w :=
  fun _ hQ => (hw.contDiffAt (ho.mem_nhds hQ)).analyticAt

theorem Stage.fixed (h : Stage U S) (ho : IsOpen U) : Fixed U S := by
  induction h with
  | start => exact .start
  | pushLines v w hv hw _ step ih =>
    exact .nextGate v w (controls_of_smooth ho hv) (controls_of_smooth ho hw) ih step

theorem Wire.analytic (h : Wire U b S p) (ho : IsOpen U) :
    AnalyticLine U S (fun Q => taylor (b Q) (p Q)) := by
  obtain ⟨w,hw,e⟩ := h
  exact ⟨w,controls_of_smooth ho hw,e⟩

variable {K : Set Ambient}

theorem Controls.bound {w : Ambient → Fin n → ℝ} (h : Controls U w)
    (hc : IsCompact K) (hs : K ⊆ U) : ∃ B : ℝ, ∀ Q ∈ K, ‖w Q‖ ≤ B :=
  hc.exists_bound_of_continuousOn fun Q hQ => (h Q (hs hQ)).continuousAt.continuousWithinAt

theorem Fixed.bound (h : Fixed U S) (hc : IsCompact K) (hs : K ⊆ U) :
    ∃ B : ℝ, ∀ Q ∈ K, Built B n (S Q) := by
  induction h with
  | start => exact ⟨0,fun _ _ => .start⟩
  | nextGate v w hv hw _ step ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := hv.bound hc hs
    obtain ⟨c,hc'⟩ := hw.bound hc hs
    refine ⟨max a (max b c), fun Q hQ => ?_⟩
    rw [step Q (hs hQ)]
    exact .append ((ha Q hQ).mono (le_max_left ..))
      ⟨v Q,(hb Q hQ).trans ((le_max_left ..).trans (le_max_right ..)),rfl⟩
      ⟨w Q,(hc' Q hQ).trans ((le_max_right ..).trans (le_max_right ..)),rfl⟩

theorem AnalyticLine.bound (h : AnalyticLine U S p) (hc : IsCompact K) (hs : K ⊆ U) :
    ∃ B : ℝ, ∀ Q ∈ K, Read B (S Q) (p Q) := by
  obtain ⟨w,hw,he⟩ := h
  obtain ⟨B,hB⟩ := hw.bound hc hs
  exact ⟨B, fun Q hQ => ⟨w Q,hB Q hQ,he Q (hs hQ)⟩⟩

/-- On any compact subset the very same construction also yields the original
bounded seven-product predicate, with a common bound on every raw weight. -/
theorem Layout.bound {f g : Ambient → ℝ[X]} (h : Layout U p f g)
    (hc : IsCompact K) (hs : K ⊆ U) :
    ∃ B : ℝ, ∀ Q ∈ K, Seven B (p Q) (f Q) (g Q) := by
  obtain ⟨R,hR,hf,hg,hp⟩ := h
  obtain ⟨a,ha⟩ := hR.bound hc hs
  obtain ⟨b,hb⟩ := hf.bound hc hs
  obtain ⟨c,hc'⟩ := hg.bound hc hs
  obtain ⟨d,hd⟩ := hp.bound hc hs
  refine ⟨max (max a b) (max c d), fun Q hQ => ⟨R Q,?_,?_,?_,?_⟩⟩
  · exact (ha Q hQ).mono ((le_max_left ..).trans (le_max_left ..))
  · exact (hb Q hQ).mono ((le_max_right ..).trans (le_max_left ..))
  · exact (hc' Q hQ).mono ((le_max_left ..).trans (le_max_right ..))
  exact (hd Q hQ).mono ((le_max_right ..).trans (le_max_right ..))

#print axioms Stage.fixed
#print axioms Layout.bound
end
end MF25.OrdinaryGauge.AnalyticProgram
