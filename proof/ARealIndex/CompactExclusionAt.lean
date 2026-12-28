module

public import ARealIndex.Exhaustion
public import ARealIndex.LocalCrossingAt

@[expose] public section
namespace MultiplicationBudget.ARealIndex
open Set Filter Topology
noncomputable section

theorem compact_exclusion_at (H : ℝ → ℝ → ℝ)
    (hH : ∀ y : ℝ, ContinuousAt (fun p : ℝ × ℝ => H p.1 p.2) (0,y))
    (y₀ ε B : ℝ) (hε : 0<ε) (hroot : ∀ y, H 0 y=0 → y=y₀) :
    ∃ δ : ℝ, 0<δ ∧ ∀ t y, |t|<δ → |y|≤B → H t y=0 →
      y∈Ioo (y₀-ε) (y₀+ε) := by
  let K := Icc (-B) B ∩ (Ioo (y₀-ε) (y₀+ε))ᶜ
  have hK : IsCompact K := isCompact_Icc.inter_right isOpen_Ioo.isClosed_compl
  let U : Set (ℝ × ℝ) := {p | H p.1 p.2≠0}
  have hsub : ({0} : Set ℝ) ×ˢ K ⊆ interior U := by
    intro p hp
    have h0 : p.1=0 := hp.1
    have hy : p.2∈K := hp.2
    have hne : H 0 p.2≠0 := by
      intro hz
      have hy0 := hroot p.2 hz
      apply hy.2
      rw [hy0]
      constructor <;> linarith
    rw [mem_interior_iff_mem_nhds]
    have he : U∈𝓝 (0,p.2) := (hH p.2).eventually_ne hne
    rwa [←h0] at he
  obtain ⟨V,W,hV,_,h0,hW,hVW⟩ := generalized_tube_lemma isCompact_singleton hK isOpen_interior hsub
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hV 0 (h0 (by simp))
  refine ⟨δ,hδ,?_⟩
  intro t y ht hy hz
  by_contra hy'
  have htV : t∈V := hball (by simpa [Metric.mem_ball,Real.dist_eq] using ht)
  have hyW : y∈W := hW ⟨abs_le.mp hy,hy'⟩
  have hh : (t,y)∈U := interior_subset (hVW ⟨htV,hyW⟩)
  exact hh hz

end
end MultiplicationBudget.ARealIndex
