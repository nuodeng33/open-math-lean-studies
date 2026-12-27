module

public import StructureCompetition.Transition45.Compact
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Data.Set.Card

/-! One strictly positive separation works on all nearby fibers, including the empty one. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P I S : Type*} [TopologicalSpace P] [MetricSpace S] {p : P}
    {v : I → P → S}

def Separated (δ : ℝ) (x : I → S) : Prop :=
  ∀ i j, i ≠ j → δ < dist (x i) (x j)

theorem Separated.injective {δ : ℝ} {x : I → S} (h : Separated δ x) (hd : 0 < δ) :
    Function.Injective x := by
  intro i j he
  by_contra ne
  exact (dist_pos.mp (hd.trans (h i j ne))) he

theorem separated_near [Finite I] (hv : ∀ i, ContinuousAt (v i) p)
    (hi : Function.Injective fun i => v i p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ q in 𝓝 p, Separated δ (fun i => v i q) := by
  have h : ∀ᶠ z : ℝ × P in 𝓝 (0,p), Separated z.1 (fun i => v i z.2) := by
    unfold Separated
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases he : i = j
    · exact Eventually.of_forall fun _ ne => (ne he).elim
    have h₁ : Tendsto Prod.snd (𝓝 ((0:ℝ),p)) (𝓝 p) := continuousAt_snd
    have h₂ : Tendsto Prod.fst (𝓝 ((0:ℝ),p)) (𝓝 0) := continuousAt_fst
    exact (h₂.eventually_lt (((hv i).comp h₁).dist ((hv j).comp h₁))
      (dist_pos.mpr (hi.ne he))).mono fun _ lt _ => lt
  rw [nhds_prod_eq] at h
  have he : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ q in 𝓝 p, Separated δ (fun i => v i q) :=
    h.curry.filter_mono nhdsWithin_le_nhds
  exact ((show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin).and he).exists

end
end StructureCompetition.Transition45
