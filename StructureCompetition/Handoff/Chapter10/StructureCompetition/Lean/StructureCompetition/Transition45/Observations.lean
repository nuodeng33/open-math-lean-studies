module

public import StructureCompetition.Transition45.Witness

/-! Fix the visible labels of a chamber before testing shape collisions or zero reciprocal positions. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    {p : P} {F : P × X → Y} {G : Set (P × X)} {D : P × X → ℝ}
    {y : Site → X} {W : P → Shape} {b : ∀ i, Tag i → P → X}
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    {m : P × X → S} {k : P × X → ℝ} {σ : Signs} {U : Set X}

abbrev Index (σ : Signs) := {i : Sigma Tag // included σ i.1}

def observe (σ : Signs) (b : ∀ i, Tag i → P → X) (m : P × X → S)
    (i : Index σ) (q : P) := m (q,label b i.val q)

def Simple (σ : Signs) (b : ∀ i, Tag i → P → X) (m : P × X → S)
    (k : P × X → ℝ) (q : P) := Sees (observe σ b m) (observe σ b k) q

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem Simple.distinct (h : Simple σ b m k p) (side : chamber σ (W p)) :
    Distinct m (label b) (visible (active W)) p := by
  intro i j hi hj eq
  let u : Index σ := ⟨i,(side.visible_iff i).mp hi⟩
  let v : Index σ := ⟨j,(side.visible_iff j).mp hj⟩
  exact by_contra fun ne => h.1 u v (fun e => ne (congrArg Subtype.val e)) eq

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem Simple.test (h : Simple σ b m k p) (side : chamber σ (W p))
    (i : Sigma Tag) (hi : visible (active W) p i) : k (p,label b i p) ≠ 0 :=
  h.2 ⟨i,(side.visible_iff i).mp hi⟩

theorem observe_analytic {i : Index σ} (hm : AnalyticAt ℝ m (p,label b i.val p))
    (hb : AnalyticAt ℝ (label b i.val) p) :
    AnalyticAt ℝ (observe σ b m i) p :=
  hm.comp_of_eq (analyticAt_id.prod hb) rfl

end
end StructureCompetition.Transition45
