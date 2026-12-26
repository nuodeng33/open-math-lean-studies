module

public import RankCompetition.NR01.TransferThirtyTags

/-! At most six positions avoid a given base. Each such
position omits two of the remaining labels, and each of
those labels is omitted at most twice. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Odd.Thirty

variable {F : System} {i j : Site} {k : Label}

lemma Side.small (A : Side) {H : Finset Site} {S : Finset Label}
    (hs : S.card = 5) (ha : ∀ j ∈ H, A.mask j ⊆ S) : H.card ≤ 2 := by
  rcases eq_empty_or_nonempty H with h|⟨i,hi⟩
  · rw [h,card_empty];decide
  obtain ⟨k,hk,hk'⟩ := not_subset.mp (show ¬ S ⊆ A.mask i from fun ht => by
    have h := card_le_card ht
    rw [hs,A.size] at h
    omega)
  have he : S = insert k (A.mask i) := (eq_of_subset_of_card_le (insert_subset hk (ha i hi))
    (by rw [hs,card_insert_of_notMem hk',A.size])).symm
  obtain ⟨t,ht⟩ := A.next hk'
  have hh : H ⊆ {i,t} := by
    intro j hj
    by_cases e : j = i
    · rw [e];exact mem_insert_self _ _
    have hu : A.mask j ⊆ insert k (A.mask i) := he ▸ ha j hj
    have hv : k ∈ A.mask j := by
      by_contra h
      have hb : A.mask j ⊆ A.mask i := fun a ha =>
        (mem_insert.mp (hu ha)).resolve_left fun he => h (he ▸ ha)
      exact e (A.inj (eq_of_subset_of_card_le hb ((A.size i).trans_le (A.size j).ge)))
    exact mem_insert_of_mem (mem_singleton.mpr ((show A.Step i j k from ⟨hk',hv,hu⟩).unique ht))
  exact (card_le_card hh).trans (by rw [card_pair ht.ne])

namespace Block

variable (P : Block F)

lemma small : P.D.card ≤ 6 := by
  have hs : P.baseᶜ.card = 6 := by rw [card_compl,P.size,Fintype.card_fin]
  have hm (j : Site) (hj : j ∈ P.D) : F.Y.mask j ⊆ P.baseᶜ :=
    fun _ hl => mem_compl.mpr fun hb => disjoint_left.mp (mem_away.mp hj) hb hl
  have ha (j : Site) (hj : j ∈ P.D) :
      ∑ l ∈ P.baseᶜ, (if l ∉ F.Y.mask j then 1 else 0) = 2 := by
    rw [← card_filter,show P.baseᶜ.filter (fun l => l ∉ F.Y.mask j) =
      P.baseᶜ \ F.Y.mask j by ext; simp,card_sdiff_of_subset (hm j hj),hs,F.Y.size]
  have hb (l : Label) (hl : l ∈ P.baseᶜ) :
      ∑ j ∈ P.D, (if l ∉ F.Y.mask j then 1 else 0) ≤ 2 := by
    rw [← card_filter]
    apply F.Y.small (S := P.baseᶜ.erase l) (by rw [card_erase_of_mem hl,hs])
    intro j hj a ha
    obtain ⟨hj,hn⟩ := mem_filter.mp hj
    exact mem_erase.mpr ⟨fun h => hn (h ▸ ha),hm j hj ha⟩
  have hh := sum_le_sum hb
  rw [sum_comm,sum_congr rfl ha,sum_const,sum_const,smul_eq_mul,smul_eq_mul,hs] at hh
  omega

lemma step (hi : i ∈ P.C) (hj : j ∈ P.C) (hij : i ≠ j) :
    F.X.Step i j (P.tag j) := by
  refine ⟨?_,P.tag_mem hj,?_⟩
  · rw [(P.tagged hi).2,mem_insert]
    exact fun h => hij (P.tag_inj hi hj ((h.resolve_right (P.tagged hj).1).symm))
  rw [(P.tagged hj).2]
  exact insert_subset_insert _ (mem_common.mp hi)

lemma other (hi : i ∈ P.C) (hj : j ∈ P.C) (hij : i ≠ j) : P.tag i ∉ F.X.mask j :=
  (P.step hj hi hij.symm).1

lemma same (hi : i ∈ P.C) (hj : j ∈ P.C) (ht : F.X.Step i j k) : k = P.tag j := by
  have hh := ht.2.1
  rw [(P.tagged hj).2] at hh
  exact (mem_insert.mp hh).resolve_right (fun h => ht.1 (mem_common.mp hi h))

lemma kept (hi : i ∈ P.C) (hj : j ∉ P.C) (ht : F.X.Step i j k) : P.tag i ∈ F.X.mask j := by
  by_contra h
  have hr := ht.reverse (P.tag_mem hi) h
  apply hj
  apply mem_common.mpr
  intro l hl
  exact (mem_insert.mp (hr.2.2 ((mem_common.mp hi) hl))).resolve_left
    fun he => (P.tagged hi).1 (he ▸ hl)

end Block

end RankCompetition.NR01.Odd.Thirty
