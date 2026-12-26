module

public import RankCompetition.NR01.TransferThirtyMoves

/-! For a block based at zero there is a unique unused
label on the incidence. Its value on the opposite face
is a first harmonic. Alternating signs place the matching
pivot at the last position of that face. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Odd.Thirty

open RankCompetition.NR01.Transfer

variable {F : System} {z : Site}

theorem System.reserve (F : System) :
    ∃ k ∉ F.X.mask 0, k ∉ F.Y.mask 0 ∧ k ∈ F.Y.mask 1 ∧ k ∈ F.X.mask 1 := by
  have hd := F.disjoint (i := 0) (j := 0) (Or.inl (zero_add _))
  have hm : (F.X.mask 0 ∪ F.Y.mask 0)ᶜ.card = 1 := by
    rw [card_compl,card_union_of_disjoint hd,F.X.size,F.Y.size,Fintype.card_fin]
  obtain ⟨k,hk⟩ := card_eq_one.mp hm
  have ht : k ∉ F.X.mask 0 ∪ F.Y.mask 0 :=
    mem_compl.mp (hk.symm ▸ mem_singleton_self _)
  have hx : k ∉ F.X.mask 0 := fun h => ht (mem_union_left _ h)
  have hy : k ∉ F.Y.mask 0 := fun h => ht (mem_union_right _ h)
  refine ⟨k,hx,hy,?_,?_⟩
  · obtain ⟨l,hl,hl'⟩ := not_subset.mp
      (show ¬F.Y.mask 1 ⊆ F.Y.mask 0 from fun h =>
        (by decide : (1:Site) ≠ 0) (F.Y.inj (eq_of_subset_of_card_le h (by exact (F.Y.size 0).trans_le (F.Y.size 1).ge))))
    have hc : l ∈ (F.X.mask 0 ∪ F.Y.mask 0)ᶜ := mem_compl.mpr fun h => disjoint_left.mp
      (F.disjoint (Or.inr (zero_add _))) ((mem_union.mp h).resolve_right hl') hl
    rw [hk,mem_singleton] at hc
    exact hc ▸ hl
  obtain ⟨l,hl,hl'⟩ := not_subset.mp
    (show ¬F.X.mask 1 ⊆ F.X.mask 0 from fun h =>
      (by decide : (1:Site) ≠ 0) (F.X.inj (eq_of_subset_of_card_le h (by exact (F.X.size 0).trans_le (F.X.size 1).ge))))
  have hc : l ∈ (F.X.mask 0 ∪ F.Y.mask 0)ᶜ := mem_compl.mpr fun h => disjoint_left.mp
    (F.disjoint (Or.inr (add_zero _))) hl ((mem_union.mp h).resolve_left hl')
  rw [hk,mem_singleton] at hc
  exact hc ▸ hl

namespace Block

variable (P : Block F)

lemma gate (hz : F.Y.Step 0 z (P.tag 0)) :
    ∃ k, k ∉ F.X.mask 0 ∧ k ∉ F.Y.mask 0 ∧ k ∉ F.Y.mask z ∧
      k ∈ F.Y.mask 1 ∧ F.X.Step 0 1 k := by
  obtain ⟨k,hx,hy,h₁,h₂⟩ := F.reserve
  have hk : k ≠ P.tag 0 := fun e => hx (e.symm ▸ P.tag_mem P.zero)
  have hsub : F.X.mask 1 ⊆ insert k (F.X.mask 0) := by
    have ht : insert k (F.X.mask 0) = (F.Y.mask 0)ᶜ := by
      refine eq_of_subset_of_card_le (insert_subset (mem_compl.mpr hy) ?_) ?_
      · exact fun _ h => mem_compl.mpr (disjoint_left.mp (F.disjoint (Or.inl (zero_add _))) h)
      rw [card_insert_of_notMem hx,card_compl,F.X.size,F.Y.size,Fintype.card_fin]
    rw [ht]
    exact fun _ h => mem_compl.mpr (disjoint_left.mp (F.disjoint (Or.inr (add_zero _))) h)
  exact ⟨k,hx,hy,fun h => hy ((mem_insert.mp (hz.2.2 h)).resolve_left hk),h₁,hx,h₂,hsub⟩

theorem last (hz : F.Y.Step 0 z (P.tag 0)) {t : Site} (ht : t ∈ P.D) : t ≤ z := by
  by_contra! hh
  obtain ⟨k,_,h₀,hz',h₁,hk⟩ := P.gate hz
  let f := fun j => value (j+1) - P.factor 0 1*value j
  have hw : AffineWave f := by simpa [f,sub_eq_add_neg] using value_combo 1 0 1 (-P.factor 0 1)
  have he (j) (hj : j ∈ P.D) : f j = F.X.val 1 k * F.Y.val j k := by
    have h := P.along P.zero hj hk
    rw [zero_add,add_comm 1] at h
    unfold f
    rw [h,add_sub_cancel_left]
  have hp : 0 < f 1 := by
    rw [he 1 P.pair.2]
    exact mul_pos (F.X.pos hk.2.1) (F.Y.pos h₁)
  have hq := hw.no_alternate (by decide) (by decide : (0:Site)<1)
    (P.beyond hz) hh (by rw [he 0 P.pair.1,F.Y.off.mp h₀,mul_zero]) hp.le
    (by rw [he z (P.member hz),F.Y.off.mp hz',mul_zero])
    (by rw [he t ht];exact mul_nonneg (F.X.nn _ _) (F.Y.nn _ _))
  exact hp.ne' (hq _)

end Block

end RankCompetition.NR01.Odd.Thirty
