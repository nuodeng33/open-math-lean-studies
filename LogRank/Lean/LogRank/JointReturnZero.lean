module

public import LogRank.JointReturnPolicy

/-! A single exact strategy forces every positive menu budget and the
competitive advantage to have zero error, including empty target sets. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointAddress

open Finset Matrix LogRankConjecture StructureCompetition
open PairBlock SlotMenu SlotMove RelayCost JointSelect
open scoped Classical

variable {X Y : Type} {s d k n b : ℕ} {t : ℝ} {f : X → Y → Bool}

private theorem empty_menu {D : Type} [PseudoMetricSpace D] {I : Type*} [Nonempty I]
    (L : I → Set D) (j : ℕ) (hj : 1 ≤ j) : W L ∅ j = 0 := by
  have he : {r | ∃ T : Finset I, ∃ hT : T.Nonempty, T.card ≤ j ∧ r = menuErr L ∅ T hT}
      = {(0:ℝ)} := by
    ext r
    constructor
    · rintro ⟨T,hT,_,rfl⟩
      simp [menuErr]
    intro hr
    obtain ⟨i⟩ := ‹Nonempty I›
    refine ⟨{i},singleton_nonempty i,by simpa using hj,?_⟩
    simpa [menuErr] using hr
  rw [StructureCompetition.W,he,csInf_singleton]

theorem single_zero [Fintype X] [Fintype Y] {a : Policy X Y k}
    {K : Set (X → Y → ℝ)} (hK : IsCompact K) (ha : K ⊆ attainable t a) (ht : 0 ≤ t) :
    let L := fun u : Policy X Y k => attainable t u
    (∀ j : ℕ, 1 ≤ j → W L K j = 0) ∧ W_inf L K = 0 ∧ Gamma L K = 0 := by
  intro L
  have hz (j : ℕ) (hj : 1 ≤ j) : W L K j = 0 := by
    rcases K.eq_empty_or_nonempty with h|h
    · rw [h]
      exact empty_menu L j hj
    have hu := W_le_menuErr L hK h {a} (singleton_nonempty a) (by simpa using hj)
    refine le_antisymm (hu.trans ?_) ((W_inf_nonneg L hK h).trans
      (W_inf_le_W L hK h (available ht) hj))
    apply (menuErr_le_iff _ h _ _ _ hK).mpr
    intro F hF
    exact (Finset.inf'_le (f := fun u => strategyErr L u F) (mem_singleton_self a)).trans
      (contained (ha hF))
  have hw : W_inf L K = 0 := by
    rcases K.eq_empty_or_nonempty with h|h
    · simp [h,W_inf]
    exact le_antisymm ((W_inf_le_W L hK h (available ht) le_rfl).trans (hz 1 le_rfl).le)
      (W_inf_nonneg L hK h)
  refine ⟨hz,hw,?_⟩
  change W L K 1 - W_inf L K = 0
  rw [hz 1 le_rfl,hw,sub_zero]

end LogRank.JointAddress
