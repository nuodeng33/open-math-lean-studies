module

public import TensorFrontiers.TR10.HighDegree.Costs

/-! Packing one independent direction per new slot by successive enlargement. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.HighDegree

variable {d n r : ℕ}

namespace System

variable {T : Tensor d n} {F : Frame T r} (S : System F)
  {x : Config d n} {I J K : Finset (Fin d)} {P W : Plane r} {v : Space r}

def packed (P : Plane r) (v : Space r) (K : Finset (Fin d)) (z : Config d n) :
    Plane r :=
  P ⊔ Submodule.span ℂ {w | ∃ i ∈ K, (S.R i (z i))⁻¹ *ᵥ v = w}

theorem packed_le {z : Config d n} (hP : P ≤ W)
    (h : ∀ i ∈ K, (S.R i (z i))⁻¹ *ᵥ v ∈ W) :
    S.packed P v K z ≤ W := by
  refine sup_le hP (Submodule.span_le.mpr ?_)
  rintro _ ⟨i, hi, rfl⟩
  exact h i hi

theorem packed_mem (P : Plane r) (v : Space r) (K : Finset (Fin d)) (z : Config d n)
    {i : Fin d} (hi : i ∈ K) : (S.R i (z i))⁻¹ *ᵥ v ∈ S.packed P v K z :=
  Submodule.mem_sup_right (Submodule.subset_span ⟨i, hi, rfl⟩)

theorem pack (hP : P ≤ W)
    (hK : ∀ i ∈ K, Available F i ∧ P ⊔ S.reach i v = W) :
    ∃ z : Config d n, (∀ i ∈ K, (S.R i (z i)).det ≠ 0) ∧
      S.packed P v K z ≤ W ∧
      min (finrank ℂ W) (finrank ℂ P + K.card) ≤ finrank ℂ (S.packed P v K z) := by
  induction K using Finset.induction_on with
  | empty =>
    refine ⟨0, by simp, S.packed_le hP (by simp), ?_⟩
    rw [Finset.card_empty, add_zero]
    exact le_trans (min_le_right _ _) (Submodule.finrank_mono le_sup_left)
  | @insert i K hi ih =>
    obtain ⟨z, hz, hzW, hdim⟩ := ih fun k hk => hK k (mem_insert_of_mem hk)
    let Q := S.packed P v K z
    have hP' : P ≤ Q := le_sup_left
    obtain ⟨ha, he⟩ := hK i (mem_insert_self _ _)
    have choose_dir :
        ∃ u, (S.R i u).det ≠ 0 ∧ (Q = W ∨ (S.R i u)⁻¹ *ᵥ v ∉ Q) := by
      by_cases hq : Q = W
      · exact ⟨S.c, by rw [S.R_base ha]; simp, .inl hq⟩
      by_contra! hn
      apply hq
      apply le_antisymm hzW
      rw [← he]
      refine sup_le hP' (Submodule.span_le.mpr ?_)
      rintro _ ⟨u, hu, rfl⟩
      exact (hn u hu).2
    obtain ⟨u, hu, ht⟩ := choose_dir
    let y := Function.update z i u
    have hy (j : Fin d) (hj : j ∈ insert i K) : (S.R j (y j)).det ≠ 0 := by
      by_cases hji : j = i
      · simpa [y, hji] using hu
      rw [show y j = z j from Function.update_of_ne hji _ _]
      exact hz j ((mem_insert.mp hj).resolve_left hji)
    have hQQ : Q ≤ S.packed P v (insert i K) y := by
      apply S.packed_le le_sup_left
      intro j hj
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      have hm := S.packed_mem P v (insert i K) y (mem_insert_of_mem hj)
      rwa [show y j = z j from Function.update_of_ne hji _ _] at hm
    refine ⟨y, hy, S.packed_le hP ?_, ?_⟩
    · intro j hj
      have hsub : S.reach j v ≤ W := le_trans le_sup_right (hK j hj).2.le
      exact hsub (Submodule.subset_span ⟨y j, hy j hj, rfl⟩)
    · have hd : min (finrank ℂ W) (finrank ℂ P + K.card) ≤ finrank ℂ Q := hdim
      rcases ht with heq | hn
      · exact le_trans (min_le_left _ _)
          (Submodule.finrank_mono (heq ▸ hQQ : W ≤ S.packed P v (insert i K) y))
      have hlt : Q < S.packed P v (insert i K) y := by
        refine lt_of_le_not_ge hQQ fun heq => hn ?_
        have hx := S.packed_mem P v (insert i K) y (mem_insert_self i K)
        rw [show y i = u from Function.update_self _ _ _] at hx
        exact heq hx
      have hg := Submodule.finrank_lt_finrank_of_lt hlt
      rw [card_insert_of_notMem hi]
      omega

/-- If the private directions of one slot are covered by independent choices
of other slots, one can remove it from the tangent basis. -/
theorem replace (hx : Large F.m x I) (hJ : J ⊆ I) (hK : Disjoint I K)
    (he : ∀ k ∈ K, dirs F.m x J ⊔ S.reach k (F.m x) = dirs F.m x I)
    (hdim : finrank ℂ (dirs F.m x I) ≤ finrank ℂ (dirs F.m x J) + K.card) :
    ∃ y, Large F.m y (J ∪ K) := by
  obtain ⟨z, hz, hsub, hsize⟩ :=
    S.pack (dirs_mono hJ) fun k hk =>
      ⟨available_of_large hx (fun e => Finset.disjoint_left.mp hK e hk), he k hk⟩
  rw [min_eq_left hdim] at hsize
  have heq := Submodule.eq_of_le_of_finrank_le hsub hsize
  obtain ⟨y, A, _, hy, ha, hcom, hb, hm⟩ := S.carry hx hK z hz
  have hn : F.m y ≠ 0 := by
    rw [hb]
    exact fun h => hx.nz (Matrix.mulVec_injective_of_isUnit (regular A ha)
      (h.trans (mulVec_zero A).symm))
  refine ⟨y, hn, fun w hw => le_trans (hx.bound w hw) (rank_carried ha ?_)⟩
  change dirs F.m x I ≤ (dirs F.m y (J ∪ K)).comap A.mulVecLin
  rw [← heq]
  apply S.packed_le
  · apply carry_le
    · rw [← hb]
      exact dirs_base _ _ _
    intro i hi u
    rw [← hm i (hJ hi) u]
    exact dirs_update (mem_union.mpr (.inl hi)) _
  intro k hk
  have hkI : k ∉ I := fun e => Finset.disjoint_left.mp hK e hk
  have hr : (S.R k (y k)).det ≠ 0 := by rw [hy k hk]; exact hz k hk
  change A *ᵥ (S.R k (z k))⁻¹ *ᵥ F.m x ∈ dirs F.m y (J ∪ K)
  rw [← hy k hk, S.carry_reach hcom hb (available_of_large hx hkI) hr]
  exact dirs_update (mem_union.mpr (.inr hk)) _

end System

end TensorFrontiers.TR10.HighDegree
