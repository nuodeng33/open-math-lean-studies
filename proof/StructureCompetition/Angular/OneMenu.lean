module

public import StructureCompetition.Angular.ShortArcs

/-! Exact one-entry criterion for compact tests meeting every direction, with an arbitrary compatible target metric. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

variable {P E : Type*} [TopologicalSpace P] [MetricSpace E] {K : Set E} {g : P → E}

theorem full_zero (hg : Function.Surjective g) (hk : IsCompact K) (hn : K.Nonempty)
    {c : ConnectedComponents (stableCore g)} (he : closure (g '' stableComponentSet g c)=univ) :
    W_M g K 1=0 := by
  have hh : closure (g '' stableComponentSet g c)=closure (range g) := by
    rw [hg.range_eq,closure_univ,he]
  exact (one_suffices hh hk hn le_rfl).trans (onto_target hg hn)

theorem finite_positive [Finite (ConnectedComponents (stableCore g))]
    (hk : IsCompact K) (hn : K.Nonempty)
    (hd : closure (g '' stableCore g)=univ)
    (hm : ∀ c, ¬K⊆closure (g '' stableComponentSet g c)) : 0<W_M g K 1 := by
  have he : globalClosure (fun c => g '' stableComponentSet g c)=univ := by
    rw [globalClosure,←image_iUnion,iUnion_stableComponentSet,hd]
  have hu : (stableCore g).Nonempty := by
    by_contra! h
    rw [h,image_empty,closure_empty] at hd
    obtain ⟨x,hx⟩ := hn
    exact (show x∉(∅ : Set E) from notMem_empty _)
      (hd.symm ▸ mem_univ x)
  obtain ⟨x,hx⟩ := hu
  have hi : Nonempty (ConnectedComponents (stableCore g)) := ⟨ConnectedComponents.mk ⟨x,hx⟩⟩
  exact ((W_inf_eq_zero_and_W_one_pos_iff _ hk hn
    (fun c => (stableComponentSet_nonempty g c).image g)).mpr
      ⟨by rw [he];exact subset_univ _,hm⟩).2

variable {d : ℕ} {f : ℂ → ℂ} {φ : ℝ → ℝ} {ν : ℤ} {t s : ℝ}

def MeetsRays (e : ℂ ≃ₜ E) (K : Set E) :=
  ∀ t, ∃ r : ℝ, 0<r ∧ e (r • ray t)∈K

theorem MapData.target_dense (h : MapData d f φ ν) (e : ℂ ≃ₜ E) :
    closure ((e ∘ f) '' stableCore (e ∘ f))=univ := by
  have hd := Dense.mono (robustLocus_subset_stableCore _) h.dense_robust
  rw [stable_target h.onto e,image_comp,←e.image_closure,h.dense_image hd,
    h.onto.range_eq,closure_univ,image_univ,e.surjective.range_eq]

theorem MapData.criterion (h : MapData d f φ ν) (e : ℂ ≃ₜ E) (hk : IsCompact K)
    (hr : MeetsRays e K) :
    0<W_M (e ∘ f) K 1 ↔ AtThreshold φ ν ∧ ShortPieces φ := by
  obtain ⟨r,_,hr'⟩ := hr 0
  have hn : K.Nonempty := ⟨_,hr'⟩
  obtain ⟨g,hg⟩ := (stable_components f).closed_output h.onto e
  constructor
  · intro hp
    by_contra he
    obtain ⟨c,hc⟩ := h.some_full he
    have hz := full_zero (e.surjective.comp h.onto) hk hn
      (c := g c) (by rw [(hg c).2,hc,image_univ,e.surjective.range_eq])
    exact hp.ne' hz
  rintro ⟨⟨rfl,he⟩,hs⟩
  have := h.finite_components he
  have := Finite.of_surjective g g.surjective
  apply finite_positive hk hn (h.target_dense e)
  intro i hi
  obtain ⟨c,rfl⟩ := g.surjective i
  obtain ⟨t,ht⟩ := h.each_misses ⟨rfl,he⟩ hs c
  obtain ⟨r,hr,hm⟩ := hr t
  have hh := hi hm
  rw [(hg c).2] at hh
  exact ht r hr ((e.injective.mem_set_image ..).mp hh)

end
end StructureCompetition.Angular
