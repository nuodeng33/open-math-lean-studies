module

public import PairC.Square
public import PairC.Compact
public import Mathlib.Tactic.Tauto

/-! PAIR-CHARTS. Generic closed-graph, projective chart and coordinatewise limit lemmas. -/
@[expose] public section
namespace MultiplicationBudget.PairC
open Filter Topology Set ABCCommon
noncomputable section

variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]

lemma transfer_closed {C : Set α} {x : α} {u : ℕ → α} (hc : IsClosed C)
    (h : Tendsto u atTop (𝓝 x)) (hm : ∀ᶠ n in atTop, u n ∈ C) : x ∈ C :=
  hc.mem_of_tendsto h hm

lemma seq_equation {x : α} {u : ℕ → α} (h : Tendsto u atTop (𝓝 x)) {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (he : ∀ᶠ n in atTop, f (u n) = g (u n)) : f x = g x :=
  tendsto_nhds_unique_of_eventuallyEq (hf.continuousAt.tendsto.comp h)
    (hg.continuousAt.tendsto.comp h) he

lemma graph_limit {x : α} {y : β} {S : Set (α × β)}
    (hz : (x,y) ∈ closure S) {g : α × β → β}
    (hc : Continuous g) : g (x,y) ∈ closure (g '' S) :=
  image_closure_subset_closure_image hc (mem_image_of_mem _ hz)

abbrev SqData := Base × Six

def squareGraph : Set SqData := {y | Square y.1 y.2}

lemma q_continuous : Continuous (fun y : Base × Four => q y.1 y.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [q] <;> fun_prop

lemma Z_continuous : Continuous (fun p : Base => Z p) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [Z,ρ] <;> fun_prop

end
end MultiplicationBudget.PairC
