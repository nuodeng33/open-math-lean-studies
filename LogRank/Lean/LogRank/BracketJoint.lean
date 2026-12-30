module

public import LogRank.BracketUnion

/-! Simultaneous containment of the full central region for
every binary word, with deletions chosen after the word. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Bracket

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
variable {X Y Z E I : Type} {f : X → Y → Bool} {a b d h k m n r s t : ℕ}
open Echo
variable {W W' : Submodule ℝ (Y → ℝ)} {S P : Finset Y} {v w : Y → ℝ}

variable [Fintype X] [Fintype Y] [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  [LocallyConvexSpace ℝ E] [T2Space E]

def survives (f : X → Y → Bool) (u : Y → E) (s m : ℕ) (l : Fin t → X) :=
  ∀ w : Fin t → Bool, ∀ D : Finset Y, m*D.card < Fintype.card Y →
    deep u s ⊆ hull u (fiber f univ l w \ D)

theorem from_cover (hc : Stable f d a) (hr : (bitMatrix f).rank ≤ r)
    (u : Y → E)
    {D : Finset (Finset Y)} (hd : D.card ≤ amount r s k)
    (hb : ∀ A ∈ D, Fintype.card Y ≤ 2*s*A.card)
    (hi : ∀ v ∈ (scores u).range, Fintype.card Y ≤ s*(region v).card →
      ∃ A ∈ D, A ⊆ region v) (t : ℕ) :
    (univ.filter fun l : Fin t → X => ¬survives f u s (reserve r s t) l).card *
      (bitMatrix f).rank^a ≤ countCost r s k t * Fintype.card X^t := by
  obtain ⟨B,hB,he⟩ := common hc hr hd hb t
  apply le_trans _ hB
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro l hl
  by_contra hn
  apply (mem_filter.mp hl).2
  intro w S hs c hc'
  by_contra h
  obtain ⟨v,hv,ht,hc⟩ := cap hc' h
  obtain ⟨A,hA,h₀⟩ := hi v hv ht
  have hh : fiber f A l w ⊆ S := by
    intro j hj
    obtain ⟨hj,hw⟩ := mem_filter.mp hj
    by_contra hj'
    exact (not_le.mpr (in_region.mp (h₀ hj))) (hc _ (mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,hw⟩,hj'⟩))
  exact hs.not_ge ((he l hn _ hA w).trans (Nat.mul_le_mul_left _ (card_le_card hh)))

theorem finite [FiniteDimensional ℝ E] (hc : Stable f d a) (hr : (bitMatrix f).rank ≤ r)
    (hy : Fintype.card Y ≤ 2^r) (u : Y → E) (hk : finrank ℝ E < k)
    (hs : k ≤ s) (t : ℕ) :
    (deep u s).Nonempty ∧
    (univ.filter fun l : Fin t → X => ¬survives f u s (reserve r s t) l).card *
      (bitMatrix f).rank^a ≤ countCost r s k t * Fintype.card X^t := by
  let _ := hc.right
  obtain ⟨D,hd,hb,hi⟩ := inner hy ((score_rank u).trans hk) (by omega : 0 < s)
  exact ⟨centre u (hk.trans_le hs),from_cover hc hr u hd hb hi t⟩

end LogRank.Bracket
