module

public import StructureCompetition.Transition45.RootPaths

/-! A two-sheet solution germ for a parameterized residual, including the wall and absence of other roots. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p : P} {x : X} {F : P × X → Y} {w : P → ℝ} {b : Bool → P → X}

structure Sheets (F : P × X → Y) (p : P) (x : X) (w : P → ℝ) (b : Bool → P → X) : Prop where
  wall_zero : w p = 0
  analytic : AnalyticAt ℝ w p
  through : ∀ i, b i p = x
  cont : ∀ i, ContinuousAt (b i) p
  exists_near : ∀ᶠ q in 𝓝 p, 0 ≤ w q → ∀ i, F (q,b i q) = 0
  covers : ∀ᶠ z in 𝓝 (p,x), F z = 0 → 0 ≤ w z.1 ∧ ∃ i, b i z.1 = z.2
  split : ∀ᶠ q in 𝓝 p, 0 < w q → Function.Injective (fun i => b i q) ∧
    ∀ i, AnalyticAt ℝ (b i) q
  join : ∀ᶠ q in 𝓝 p, w q = 0 → b false q = b true q

omit [NormedSpace ℝ Y] in
theorem Sheets.tendsto (h : Sheets F p x w b) (i : Bool) :
    Tendsto (fun q => (q,b i q)) (𝓝 p) (𝓝 (p,x)) := by
  rw [← h.through i]
  exact tendsto_id.prodMk_nhds (h.cont _)

omit [NormedSpace ℝ Y] in
theorem Sheets.central (h : Sheets F p x w b) :
    ∀ᶠ a in 𝓝 x, F (p,a) = 0 ↔ a = x := by
  have ht : Tendsto (fun a => (p,a)) (𝓝 x) (𝓝 (p,x)) := tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually h.covers] with a he
  constructor
  · intro hz
    obtain ⟨i,hi⟩ := (he hz).2
    exact hi.symm.trans (h.through i)
  rintro rfl
  exact h.through false ▸ h.exists_near.self_of_nhds h.wall_zero.ge false

end
end StructureCompetition.Transition45
