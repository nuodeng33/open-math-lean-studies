module

public import StructureCompetition.Transition45.Observations

/-! A common neighborhood for exact counts, branch analyticity and the observation tests. -/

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

def Counted (U : Set X) (F : P × X → Y) (G : Set (P × X)) (m : P × X → S)
    (k : P × X → ℝ) (σ : Signs) (q : P) :=
  (seen U F G m q).Finite ∧ (seen U F G m q).ncard = bits σ ∧
    ∀ a ∈ validFiber U F G q, k (q,a) ≠ 0

structure Zone (U : Set X) (F : P × X → Y) (G : Set (P × X)) (m : P × X → S)
    (k : P × X → ℝ) (b : ∀ i, Tag i → P → X) (σ : Signs) (q : P) : Prop where
  finite : (validFiber U F G q).Finite
  count : (validFiber U F G q).ncard = bits σ
  shapes : ∀ i, AnalyticAt ℝ (observe σ b m i) q
  tests : ∀ i, AnalyticAt ℝ (observe σ b k i) q
  good : Simple σ b m k q → Counted U F G m k σ q

theorem Program.zone (h : Program F G p U W b)
    (hm : ∀ z, AnalyticAt ℝ m z) (hk : ∀ z, AnalyticAt ℝ k z) :
    ∀ᶠ q in 𝓝 p, ∀ σ, chamber σ (W q) → Zone U F G m k b σ q := by
  have count := h.count m
  unfold Program at h
  filter_upwards [count,h.analytic,h.exhaust] with q eq analytic all
  intro σ side
  obtain ⟨finite,num,test⟩ := eq σ side
  have ha (i : Index σ) := analytic i.val ((side.visible_iff i.val).mpr i.property)
  refine ⟨finite,num,fun i => observe_analytic (hm _) (ha i),
    fun i => observe_analytic (hk _) (ha i),?_⟩
  intro good
  obtain ⟨fin,cnt⟩ := test (good.distinct side)
  refine ⟨fin,cnt,?_⟩
  rw [all side.clear_all]
  rintro _ ⟨i,rfl⟩
  exact good.test side i.1 i.2

end
end StructureCompetition.Transition45
