module

public import PairB.Trials

/-! Continuity of the two independent columns, with variable trial position. -/
@[expose] public section
namespace MultiplicationBudget.PairB
open Polynomial ABCCommon Filter Topology Set
noncomputable section

variable {α : Type*} [TopologicalSpace α] {z : α → Data} {b : α → ℝ} {p : α → Base}

lemma cont_Z (h : Continuous p) : Continuous (fun i => Z (p i)) := by
  apply continuous_pi
  intro j
  fin_cases j <;> simp [Z,ρ] <;> fun_prop

lemma cont_pole (h : Continuous p) : Continuous (fun i => atPole (p i)) := by
  apply continuous_pi
  intro j
  fin_cases j <;> simp [atPole] <;> fun_prop

lemma cont_x (h : Continuous z) : Continuous (fun i => x (z i)) := by
  apply continuous_pi
  intro j
  fin_cases j <;> simp [x] <;> fun_prop

lemma cont_n (h : Continuous z) (hb : Continuous b) :
    Continuous (fun i => n (z i) (b i)) :=
  h.snd.snd.sub (hb.smul (cont_Z h.fst))

lemma cont_y (h : Continuous z) (hb : Continuous b) :
    Continuous (fun i => y (z i) (b i)) := by
  have hn := cont_n h hb
  have hc : Continuous (fun i => c (z i) (b i)) := by unfold c;fun_prop
  have hf : Continuous (fun i => f (z i) (b i)) := by unfold f;fun_prop
  have h₁ : Continuous (fun i => first (z i) (b i)) := (continuous_apply 0).comp hn
  have h₂ : Continuous (fun i => second (z i) (b i)) :=
    ((continuous_apply 1).comp hn).sub (h₁.mul hc)
  have h₃ : Continuous (fun i => third (z i) (b i)) :=
    ((continuous_apply 2).comp hn).sub (h₁.mul hf)
  apply continuous_pi
  intro j
  fin_cases j <;> simp [y] <;> fun_prop

end
end MultiplicationBudget.PairB
