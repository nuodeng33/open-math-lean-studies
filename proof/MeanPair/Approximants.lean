module

public import MeanPair.Uniform

/-! MEAN-PAIR. Recovering normalized nonzero leaders from joint capped approximants. -/
@[expose] public section
namespace MultiplicationBudget.MeanPair
open Polynomial ABCCommon Topology Filter Set Metric
noncomputable section

variable {m n k i : ℕ} {M D S T L A U V p q : ℝ[X]}

lemma from_joint {P : ℝ[X] → ℝ[X] → Prop} {x : Grid}
    (h : x ∈ joint 16 12 P) (hx : Regular x) :
    ∃ M D : ℝ[X], P M D ∧ ∃ a b : ℝ,
      monicM x = C a*M ∧ monicD x = C b*D ∧ Top 16 (C a*M) ∧ Top 12 (C b*D) := by
  obtain ⟨M,D,hp,hm,hd,rfl⟩ := h
  have hM := unitize_top _ hx.1
  have hD := unitize_top _ hx.2
  simp only [monicM,monicD,unitize,rebuild_vec hm,rebuild_vec hd] at hM hD ⊢
  exact ⟨_,_,hp,_,_,rfl,rfl,hM,hD⟩

lemma require_on_closure {J : Set Grid} {x : Grid} {f : Grid → ℝ}
    (h : ∀ y ∈ J, Regular y → f y = 0) (hx : Regular x) (hi : x ∈ closure J)
    (hc : ContinuousAt f x) : f x = 0 := by
  by_contra ne
  have hz := hc.eventually_ne ne
  have ht : ∀ᶠ y in 𝓝 x, Regular y := regular_open.mem_nhds hx
  have hw := mem_closure_iff_frequently.mp hi
  obtain ⟨y,hy,h',h''⟩ := (hw.and_eventually (ht.and hz)).exists
  exact h'' (h _ hy h')

lemma unitized_pair {x : Grid} (h : x ∈ jointA) (hx : Regular x) :
    Pair (monicM x) (monicD x) ∧ Top 16 (monicM x) ∧ Top 12 (monicD x) := by
  obtain ⟨M,D,hp,a,b,h₁,h₂,hm,hd⟩ := from_joint h hx
  obtain ⟨V,hv,hM,hD⟩ := hp
  rw [h₁,h₂]
  exact ⟨⟨_,hv,cMul _ hM,cMul _ hD⟩,hm,hd⟩

lemma unitized_route {x : Grid} (h : x ∈ joint 16 12 (route m n)) (hx : Regular x) :
    ∃ V : Space ℝ, Grow 4 V ∧ monicD x ∈ V ∧
      ∃ f ∈ V, ∃ g ∈ V, f.natDegree = m ∧ g.natDegree = n ∧ monicM x ∈ addRow V (f*g) := by
  obtain ⟨M,D,hp,a,b,h₁,h₂,_,_⟩ := from_joint h hx
  obtain ⟨_,_,hg,f,hf,g,hm,hd,he,hM⟩ := hp.fifth
  rw [h₁,h₂]
  exact ⟨_,hg,cMul b (newRow _ _),f,hf,g,hm,hd,he,cMul _ hM⟩

lemma route_subset (m n : ℕ) : locus m n ⊆ closure jointA := by
  apply closure_mono
  rintro _ ⟨M,D,hp,hm,hd,rfl⟩
  exact ⟨M,D,hp.pair,hm,hd,rfl⟩

end
end MultiplicationBudget.MeanPair
